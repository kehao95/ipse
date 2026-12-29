#!/usr/bin/env python3
"""Index explicit Lean theorem and lemma declarations, without elaborating them."""
import argparse
import bisect
import csv
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import time

# Match the next lexical delimiter while leaving source positions unchanged.
LEX = re.compile(r'/\-|--|r#*"|"|\u00ab')
BLOCK = re.compile(r'/\-|-/')
ESCAPED_STRING_END = re.compile(r'\\.|"', re.S)
NON_NEWLINE = re.compile(r'[^\r\n]')
COMMAND = re.compile(
    r'(?m)^([ \t]*)(?:(?:@\[[^\n]*?\][ \t]*)?'
    r'(?:(?:protected|private|public|local|scoped|noncomputable|unsafe|partial)\s+)*'
    r'(theorem|lemma|def|abbrev|instance|axiom|opaque|example|structure|class|inductive|coinductive|'
    r'namespace|section|end|mutual|variable|variables|open|export|universe|universes|include|omit|'
    r'attribute|set_option|import|prelude|elab|syntax|macro|macro_rules|elab_rules|declare_syntax_cat|'
    r'add_decl_doc|local_notation|notation|infixr|infixl|infix|prefix|postfix|initialize|builtin_initialize|'
    r'noncomputable)\b[ \t]*([^\n]*)|(#\w+|@\[)[^\n]*)'
)
NAME = re.compile(r'(?:(?:«[^»\n]+»|[^\s.:(){}\[\]⟨⟩])+\.)*(?:«[^»\n]+»|[^\s.:(){}\[\]⟨⟩])+')
DELIMITER = re.compile(r':=|[()\[\]{}⟨⟩]|\b(?:let|where)\b|(?m:^[ \t]*\|)')
PLACEHOLDER = re.compile(r'(?<![\w.])(?:sorry|admit)(?![\w.])')
IMPORT = re.compile(r'(?m)^[ \t]*(?:(?:public|meta)[ \t]+)?import[ \t]+(\S+)')
SCHEMA = """
CREATE TABLE meta(key TEXT PRIMARY KEY,value TEXT NOT NULL);
CREATE TABLE modules(id INTEGER PRIMARY KEY,path TEXT UNIQUE NOT NULL,
    code_lines INTEGER NOT NULL, local_imports INTEGER NOT NULL,
    external_imports INTEGER NOT NULL);
CREATE TABLE proofs(id INTEGER PRIMARY KEY,module_id INTEGER NOT NULL REFERENCES modules,
    name TEXT NOT NULL, qualified_name TEXT NOT NULL, kind TEXT NOT NULL, line INTEGER NOT NULL,
    end_line INTEGER NOT NULL, declaration_lines INTEGER NOT NULL,
    proof_start INTEGER, proof_lines INTEGER, proof_chars INTEGER, form TEXT NOT NULL,
    placeholder INTEGER);
CREATE TABLE targets(name TEXT PRIMARY KEY,high_level INTEGER NOT NULL);
"""

def blank(text):
    return NON_NEWLINE.sub(" ", text)


def mask(text):
    parts = []
    at = 0
    while (token := LEX.search(text, at)) is not None:
        parts.append(text[at:token.start()])
        start, end = token.span()
        mark = token[0]
        if mark == "/-":
            depth = 1
            for edge in BLOCK.finditer(text, end):
                depth += 1 if edge[0] == "/-" else -1
                if not depth:
                    end = edge.end()
                    break
            else:
                end = len(text)
            parts.append(blank(text[start:end]))
        elif mark == "--":
            stop = text.find("\n", end)
            end = len(text) if stop < 0 else stop
            parts.append(blank(text[start:end]))
        elif mark == "«":
            stop = text.find("»", end)
            end = end if stop < 0 else stop + 1
            parts.append(text[start:end])
        else:
            if mark == '"':
                for edge in ESCAPED_STRING_END.finditer(text, end):
                    if edge[0] == '"':
                        end = edge.end()
                        break
                else:
                    end = len(text)
            else:
                tail = '"' + mark[1:-1]
                stop = text.find(tail, end)
                end = len(text) if stop < 0 else stop + len(tail)
            parts.append('"' + blank(text[start + 1:end]))
        at = end
    parts.append(text[at:])
    return "".join(parts)


def body_start(source, start, end):
    depth = 0
    lets = 0
    for token in DELIMITER.finditer(source, start, end):
        mark = token[0].strip()
        if mark in ("(", "[", "{", "⟨"):
            depth += 1
        elif mark in (")", "]", "}", "⟩"):
            depth = max(0, depth - 1)
        elif depth == 0 and mark == "let":
            lets += 1
        elif depth == 0 and mark == ":=":
            if lets:
                lets -= 1
            else:
                return token.end(), "term"
        elif depth == 0 and mark == "|":
            return None, "equation-or-match"
        elif depth == 0 and mark == "where":
            return None, "where"
    return None, "unknown"


def proof_records(source):
    # Boundaries are source commands at the same or a lower indentation.
    commands = list(COMMAND.finditer(source))
    if not commands:
        return
    newlines = [i for i, ch in enumerate(source) if ch == "\n"]
    raw = source.splitlines()
    tally = [0]
    for line in raw:
        tally.append(tally[-1] + bool(line.strip()))
    scopes = []
    for i, command in enumerate(commands):
        kind = command[2]
        text = command[3] or ""
        named = NAME.match(text)
        if kind == "namespace":
            if named:
                scopes.append(named[0])
        elif kind in ("section", "noncomputable"):
            if kind == "section" or text.startswith("section"):
                scopes.append("")
        elif kind == "end":
            if scopes:
                scopes.pop()
        elif kind in ("theorem", "lemma") and named:
            name = named[0]
            if name == "where":
                continue
            qualified = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join(
                [x for x in scopes if x] + [name]
            )
            begin = command.start() + len(command[1])
            indent = len(command[1].expandtabs(8))
            stop = len(source)
            for following in commands[i + 1:]:
                if len(following[1].expandtabs(8)) <= indent:
                    stop = following.start()
                    break
            stop = begin + len(source[begin:stop].rstrip())
            decl_line = bisect.bisect_left(newlines, begin) + 1
            end_line = bisect.bisect_left(newlines, stop - 1) + 1
            start, form = body_start(source, command.start(3) + named.end(), stop)
            proof_line = proof_lines = proof_chars = placeholder = None
            if start is not None:
                body = source[start:stop]
                stripped = body.lstrip()
                if stripped:
                    first = start + len(body) - len(stripped)
                    proof_line = bisect.bisect_left(newlines, first) + 1
                    proof_lines = tally[end_line] - tally[proof_line - 1]
                    proof_chars = sum(len(piece) for piece in stripped.split())
                    placeholder = int(bool(PLACEHOLDER.search(stripped)))
                    form = "tactic" if re.match(r'by\b', stripped) else "term"
                else:
                    form = "unknown"
            yield (name, qualified, kind, decl_line, end_line,
                   tally[end_line] - tally[decl_line - 1], proof_line, proof_lines,
                   proof_chars, form, placeholder)


def build(root, destination):
    t0 = time.monotonic()
    root, destination = root.resolve(), destination.resolve()

    def git(*args):
        return subprocess.check_output(["git", "-C", root, *args], text=True)

    if destination.exists():
        raise SystemExit(f"output already exists: {destination}")
    tracked = sorted(x for x in git("ls-files", "-z", "--", "*.lean").split("\0") if x)
    modules = {x[:-5].replace("/", ".") for x in tracked}
    cfg = json.loads((root / "comparator.json").read_text())
    tmp = destination.with_suffix(destination.suffix + ".building")
    if tmp.exists():
        raise SystemExit(f"incomplete output exists: {tmp}")
    with sqlite3.connect(tmp) as conn:
        conn.executescript(SCHEMA)
        conn.executemany("INSERT INTO meta VALUES (?,?)", [
            ("commit", git("rev-parse", "HEAD").strip()),
            ("toolchain", (root / "lean-toolchain").read_text().strip()),
            ("format", "gln-proof-source-1"),
        ])
        conn.executemany("INSERT INTO targets VALUES (?,?)",
                         ((name, name.startswith("Results.")) for name in cfg["theorem_names"]))
        for i, path in enumerate(tracked, 1):
            code = mask((root / path).read_text(encoding="utf-8"))
            deps = set(IMPORT.findall(code))
            local = len(deps & modules)
            code_lines = sum(bool(x.strip()) for x in code.splitlines())
            conn.execute("INSERT INTO modules VALUES (?,?,?,?,?)",
                         (i, path, code_lines, local, len(deps) - local))
            conn.executemany(
                "INSERT INTO proofs VALUES (NULL,?,?,?,?,?,?,?,?,?,?,?,?)",
                ((i, *row) for row in proof_records(code)),
            )
            if i % 20_000 == 0:
                print(f"scanned {i:,}/{len(tracked):,} modules", file=sys.stderr, flush=True)
        conn.executescript("""
            CREATE INDEX proof_name ON proofs(qualified_name);
            CREATE INDEX proof_short_name ON proofs(name);
            CREATE INDEX proof_module ON proofs(module_id,line);
            CREATE INDEX proof_length ON proofs(proof_lines DESC,proof_chars DESC);
            CREATE INDEX proof_chars ON proofs(proof_chars DESC,proof_lines DESC);
        """)
    tmp.rename(destination)
    print(f"built {destination} in {time.monotonic() - t0:.1f}s", file=sys.stderr)


def connect(path):
    return sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)


def table(db, sql, args=()):
    rows = db.execute(sql, args)
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(c[0] for c in rows.description)
    writer.writerows(tuple("-" if value is None else value for value in row) for row in rows)


def select(args):
    with connect(args.db) as db:
        if args.action == "stats":
            table(db, "SELECT * FROM meta ORDER BY key")
            table(db, "SELECT count(*) AS lean_files, sum(code_lines) AS lean_code_lines FROM modules")
            table(db, """SELECT CASE WHEN m.path='Challenge.lean' THEN 'challenge' ELSE 'solution' END AS corpus,
              count(*) AS declarations, count(proof_lines) AS measured,
              sum(placeholder) AS explicit_placeholders, sum(proof_lines) AS proof_code_lines
              FROM proofs p JOIN modules m ON m.id=p.module_id GROUP BY corpus ORDER BY corpus""")
            return
        filters, params = [], []
        if args.action == "find":
            filters.append("(p.qualified_name=? OR p.name=?)" if args.exact else
                           "(instr(p.qualified_name,?)>0 OR instr(m.path,?)>0)")
            params.extend([args.pattern, args.pattern])
        if args.action == "top":
            filters.append("p.proof_lines IS NOT NULL")
        if args.min_lines is not None:
            filters.append("p.proof_lines >= ?")
            params.append(args.min_lines)
        if args.max_lines is not None:
            filters.append("p.proof_lines <= ?")
            params.append(args.max_lines)
        if not args.challenge:
            filters.append("m.path <> 'Challenge.lean'")
        if args.module:
            bound = args.module.replace("\\", "\\\\").replace("_", "\\_").replace("%", "\\%")
            filters.append("m.path LIKE ? ESCAPE '\\'")
            params.append(bound + "%")
        if args.max_local_imports is not None:
            filters.append("m.local_imports <= ?")
            params.append(args.max_local_imports)
        if args.high_level:
            filters.append("t.high_level=1")
        if args.action == "modules":
            where = " AND ".join(filters) or "1"
            params.append(args.limit)
            table(db, """SELECT m.path, m.local_imports, m.external_imports,
                  count(*) AS declarations, count(p.proof_lines) AS measured,
                  sum(p.proof_lines) AS proof_lines, max(p.proof_lines) AS largest_proof,
                  sum(p.proof_chars) AS proof_chars
                  FROM proofs p JOIN modules m ON m.id=p.module_id
                  LEFT JOIN targets t ON t.name=p.qualified_name
                  WHERE """ + where + """
                  GROUP BY m.id ORDER BY proof_lines DESC,proof_chars DESC,m.path LIMIT ?""", params)
            return
        if args.action == "top":
            orders = {"lines": "p.proof_lines DESC,p.proof_chars DESC",
                      "chars": "p.proof_chars DESC,p.proof_lines DESC"}
            order = orders[args.by] + ",m.path,p.line"
        else:
            order = "m.path,p.line"
        where = " AND ".join(filters) or "1"
        params.append(args.limit)
        table(db, """SELECT p.qualified_name AS theorem,m.path,p.line,p.end_line,
              p.declaration_lines,p.proof_start,p.proof_lines,p.proof_chars,p.form,
              p.placeholder,m.local_imports
              FROM proofs p JOIN modules m ON m.id=p.module_id
              LEFT JOIN targets t ON t.name=p.qualified_name
              WHERE """ + where + " ORDER BY " + order + " LIMIT ?", params)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    gen = sub.add_parser("build")
    gen.add_argument("gln", type=Path)
    gen.add_argument("db", type=Path)
    stats = sub.add_parser("stats")
    stats.add_argument("db", type=Path)
    top = sub.add_parser("top")
    top.add_argument("--by", choices=["lines", "chars"], default="lines")
    find = sub.add_parser("find")
    find.add_argument("--exact", action="store_true")
    grouped = sub.add_parser("modules")
    for cmd in (top, find, grouped):
        cmd.add_argument("db", type=Path)
        cmd.add_argument("--module", help="file path or directory prefix")
        cmd.add_argument("--limit", type=int, default=20)
        cmd.add_argument("--max-local-imports", type=int)
        cmd.add_argument("--min-lines", type=int)
        cmd.add_argument("--max-lines", type=int)
        cmd.add_argument("--high-level", action="store_true", help="Results comparator entries")
        cmd.add_argument("--challenge", action="store_true", help="include Challenge.lean")
    find.add_argument("pattern")
    args = parser.parse_args()
    if args.action == "build":
        build(args.gln, args.db)
    else:
        if getattr(args, "limit", 1) < 1:
            parser.error("--limit must be positive")
        select(args)


if __name__ == "__main__":
    main()
