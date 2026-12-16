"""Validate the v0.4 schema file supplied on the command line and cross-check names."""
from pathlib import Path
import hashlib
import json
import sys
import yaml
import jsonschema

root = Path(__file__).resolve().parents[1]
schema = Path(sys.argv[1]).read_bytes()
print("Schema SHA-256", hashlib.sha256(schema).hexdigest())
data = yaml.safe_load((root / "formalization.yaml").read_text())
jsonschema.Draft7Validator(json.loads(schema)).validate(data)
if data["version"] != "v0.4":
    sys.exit("Unexpected metadata version")
comp = json.loads((root / "comparator.json").read_text())
items = data["status"]["main_results"]
if [x["declaration"] for x in items] != comp["theorem_names"]:
    sys.exit("Metadata and Comparator declaration lists differ")
for x in items:
    if x["file"] != "Solution.lean" or set(x["axioms"]) != set(comp["permitted_axioms"]):
        sys.exit("Incorrect module or axioms in " + x["declaration"])
print("v0.4 validation passed")
print("Confirmed", len(items), "results and their declared axiom lists")
