"""python3 -m explore.generation {solve,verify,gaps} ..."""
import argparse
import sys
from pathlib import Path
from . import Limit, check, discover, encode, load, replay, slice_question, snapshot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cli = parser.add_subparsers(dest="command", required=True)
    for name in ("solve", "verify", "gaps"):
        sub = cli.add_parser(name)
        sub.add_argument("input", type=Path)
        sub.add_argument("slice" if name == "gaps" else "file")
        if name != "verify":
            sub.add_argument("--limit", type=int, default=100000)
    args = parser.parse_args()
    source = args.input.read_bytes().decode("utf8")
    if args.command == "gaps":
        q = slice_question(source, args.slice)
        cert = discover(q, args.limit)
        check(q, cert)
        print(encode({"scope": "slice-only", "goals": cert["goals"]}))
        return
    q = load(source)
    if args.command == "verify":
        status, cert = replay(q, Path(args.file).read_bytes().decode("utf8"))
    else:
        cert = discover(q, args.limit)
        text = snapshot(q, cert)
        status, cert = replay(q, text)
        with open(args.file, "x", encoding="utf8") as out:
            out.write(text)
    print(encode({"status": status, "certificate": cert}))


if __name__ == "__main__":
    try:
        main()
    except (Limit, RecursionError) as exc:
        print(encode({"status": "unresolved", "reason": str(exc)}))
        sys.exit(2)
    except (ValueError, KeyError, TypeError, IndexError, AttributeError, ArithmeticError, OSError) as exc:
        print(encode({"status": "rejected", "reason": str(exc)}), file=sys.stderr)
        sys.exit(1)
