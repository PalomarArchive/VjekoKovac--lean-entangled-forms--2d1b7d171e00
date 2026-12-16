"""Check the layout and the visible declarations before running Lean Comparator."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "comparator.json").read_text())
NAMES = CONFIG["theorem_names"]
LIBRARY = sorted((ROOT / "Entangled").glob("*.lean"))


def require(condition, message):
    if not condition:
        sys.exit(message)


def imports(text):
    return re.findall(r"^(?:public )?import (\S+)\s*$", text, re.M)


def signatures(module):
    text = (ROOT / (module + ".lean")).read_text()
    headers = re.findall(r"^theorem\s+((\w+)\b.*?)\s*:=", text, re.M | re.S)
    require(["Entangled." + n for _, n in headers] == NAMES,
            f"Different declarations or ordering in {module}")
    return {n: " ".join(h.split()) for h, n in headers}


challenge = (ROOT / "Challenge.lean").read_text()
require(imports(challenge) and all(n.startswith("Mathlib.") for n in imports(challenge)),
        "Challenge may import only Mathlib")
require(len(re.findall(r"^  sorry$", challenge, re.M)) == len(NAMES),
        "Expected one specification placeholder for each declaration")
require(signatures("Challenge") == signatures("Solution"),
        "Source signatures differ, check the header order and binders")
print(f"Matched {len(NAMES)} source theorem headers. Challenge imports only Mathlib.")

umbrella = imports((ROOT / "Entangled.lean").read_text())
require(sorted(umbrella) == sorted("Entangled." + p.stem for p in LIBRARY),
        "Entangled.lean must import every library file exactly once")
for p in [*LIBRARY, ROOT / "Entangled.lean", ROOT / "Solution.lean"]:
    text = p.read_text()
    forbidden = re.search(r"\b(?:sorry|admit|native_decide|axiom|implemented_by|extern)\b", text)
    if forbidden:
        sys.exit(f"Review token '{forbidden[0]}' in {p.name}")
    for mod in imports(text):
        require(mod.startswith(("Mathlib.", "Entangled.")) or mod == "Entangled",
                f"Unexpected import {mod} in {p.name}")
print(f"Checked imports and scanned {len(LIBRARY)} library files plus the umbrella and Solution.")
print("This text check supplements the compiler, axiom queries and Comparator.")
