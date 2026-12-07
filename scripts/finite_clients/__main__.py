"""Compile a finite presentation to exact cumulative cuts for each requested callback."""

import argparse
import json
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=argparse.FileType("r"))
    parser.add_argument("--qepcad", default="qepcad")
    parser.add_argument("--timeout", type=float, help="seconds per real-algebraic projection")
    parser.add_argument("--rational-witness", action="store_true",
                        help="emit complete rational assessments and common tremble certificates")
    args = parser.parse_args()
    try:
        from .compiler import compile_tables
    except ModuleNotFoundError as err:
        parser.exit(2, f"synthesis dependency unavailable: {err}\n")
    try:
        with args.input as source:
            rows = compile_tables(json.load(source), args.qepcad, args.timeout,
                                  rational_witness=args.rational_witness)
    except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired) as err:
        parser.exit(1, f"{err}\n")
    json.dump(rows, sys.stdout)
    print()


if __name__ == "__main__":
    main()
