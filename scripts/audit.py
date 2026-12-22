"""Generate reproducible axiom queries or audit their output. Python 3.10+."""
import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
MAIN = json.loads((ROOT / "comparator.json").read_text())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def code_lines(path):
    """Remove nested Lean block comments before scanning declarations."""
    depth = 0
    for line in path.read_text().splitlines():
        pieces = []
        start = 0
        for match in re.finditer(r"/-|-/|--", line):
            if match.start() < start:
                continue
            if depth == 0:
                pieces.append(line[start:match.start()])
                if match[0] == "--":
                    start = len(line)
                    break
            if match[0] == "/-":
                depth += 1
            elif depth and match[0] == "-/":
                depth -= 1
            start = match.end()
        if depth == 0:
            pieces.append(line[start:])
        yield "".join(pieces)
    if depth:
        sys.exit(f"Unclosed block comment in {path.name}")


def names(path):
    stack = []
    for line in code_lines(path):
        start = re.match(r"^(namespace|section) ([\w.]+)$", line)
        if start:
            stack.append(start.groups())
        end = re.match(r"^end ([\w.]+)$", line)
        if end and stack and stack[-1][1] == end[1]:
            stack.pop()
        match = re.match(r"^(?:@\[[^]]*\] )?(?:theorem|lemma) ([\w.']+)", line)
        if match:
            yield ".".join([n for k, n in stack if k == "namespace"] + [match[1]])

def audit_source():
    if set(MAIN["permitted_axioms"]) != ALLOWED:
        sys.exit("Unexpected Comparator axiom list")
    files = [ROOT / "Solution.lean", *sorted((ROOT / "Entangled").glob("*.lean"))]
    blocks = ["module\n\nimport Solution\nimport Entangled\n"]
    expected = []
    for path in files:
        ns = list(names(path))
        if path.name == "Solution.lean" and ns != MAIN["theorem_names"]:
            sys.exit("Mismatch between Solution and Comparator declaration lists")
        expected.extend(ns)
        if ns:
            blocks.append("-- " + str(path.relative_to(ROOT)))
            blocks.extend("#print axioms " + n for n in ns)
            blocks.append("")
    return expected, "\n".join(blocks)

def check_log(log, expected):
    text = log.read_text()
    results = {}
    for decl, axioms in re.findall(r"'(\S+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", text):
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        if used - ALLOWED:
            sys.exit(f"Forbidden dependency in {decl}: {used - ALLOWED}")
        results[decl] = used
    if missing := set(expected) - results.keys():
        sys.exit(f"Missing axiom reports: {sorted(missing)}")
    if "error:" in text:
        sys.exit("An error appears in the axiom log")
    print(f"Audited {len(results)} declarations, including all {len(MAIN['theorem_names'])} Comparator statements.")
    print("Dependency union:", ", ".join(sorted(set().union(*results.values()))))

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="Regenerate Axioms.lean")
    parser.add_argument("--log", type=Path)
    args = parser.parse_args()
    expected, code = audit_source()
    target = ROOT / "Axioms.lean"
    if args.write:
        target.write_text(code)
    elif target.read_text() != code:
        sys.exit("Axioms.lean is stale. Run python3 scripts/audit.py --write and review the diff.")
    if args.log:
        check_log(args.log, expected)
