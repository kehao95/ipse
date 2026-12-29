#!/bin/sh
# Kill the native scheduler during a run and replay the committed workspace.
set -eu
live=${1:?absolute path to ipse-live}
verify=${2:?absolute path to ipse}
python3 - "$live" "$verify" <<'PY'
from contextlib import closing
import pathlib
import signal
import sqlite3
import subprocess
import sys
import tempfile
import time


live, verify = sys.argv[1:]


def run(*args):
    result = subprocess.run(args, capture_output=True, text=True, timeout=8)
    if result.returncode:
        raise AssertionError(
            f"{args} exited with {result.returncode}\n{result.stdout}{result.stderr}"
        )
    return result.stdout


def snapshot(db):
    with closing(sqlite3.connect(db, timeout=1)) as conn:
        rows = conn.execute(
            "SELECT id, job_id, state, cost FROM attempts ORDER BY id"
        ).fetchall()
    return rows


with tempfile.TemporaryDirectory(prefix="ipse-live-resume-") as tmp:
    root = pathlib.Path(tmp)
    db = root / "work.ipse"
    backup = root / "backup.ipse"
    question = root / "chain.q"
    count = 34
    question.write_text(
        "ipse1 question\n"
        + "".join(f"symbol A{i} T\n" for i in range(count + 1))
        + "given seed @A0\n"
        + "".join(f"given edge{i} P @A{i} @A{i+1}\n" for i in range(count))
        + f"goal @A{count}\nend\n"
    )
    run(live, "add", db, "chain", question)

    # Wait for commits visible from a different process, then kill the
    # multi-worker scheduler. The killed attempt count is timing dependent.
    process = subprocess.Popen(
        (live, "run", db, "--steps", "10000", "--workers", "3"),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    deadline = time.monotonic() + 5
    try:
        while process.poll() is None:
            complete = sum(state == "complete" for _, _, state, _ in snapshot(db))
            if complete >= 4:
                process.kill()
                break
            if time.monotonic() > deadline:
                raise AssertionError("scheduler did not commit any work before the deadline")
            time.sleep(0.001)
    finally:
        if process.poll() is None:
            process.kill()
        log, _ = process.communicate(timeout=3)
    assert process.returncode == -signal.SIGKILL, log
    before = snapshot(db)
    committed = {job for _, job, state, _ in before if state == "complete"}
    assert len(committed) >= 4, before

    # The consistent snapshot must include all committed attempts and preserve
    # enough of the input and ready queue to continue in a new workspace.
    run(live, "backup", db, backup)
    assert snapshot(backup) == before
    for candidate in (db, backup):
        run(live, "run", candidate, "--steps", "10000", "--workers", "1")
        after = snapshot(candidate)
        assert len(after) > len(before), "no remaining work was processed"
        for original, recovered in zip(before, after):
            aid, job, state, cost = original
            assert recovered == (aid, job, "interrupted" if state == "running" else state, cost)
        assert all(
            job not in committed and state == "complete"
            for _, job, state, _ in after[len(before):]
        ), after[len(before):]
        assert all(cost == 1 for _, _, _, cost in after)
        delivered = root / (candidate.name + ".p")
        run(live, "proof", candidate, "chain", question, delivered)
        run(verify, "check", question, delivered)

    # A recognized SQLite header alone confers no workspace authority.
    unrelated = root / "unrelated.ipse"
    with closing(sqlite3.connect(unrelated)) as conn:
        conn.execute("CREATE TABLE other (value INTEGER)")
        conn.commit()
    original = unrelated.read_bytes()
    rejected = subprocess.run(
        (live, "add", unrelated, "chain", question),
        capture_output=True,
        timeout=3,
    )
    assert rejected.returncode != 0 and unrelated.read_bytes() == original
PY
