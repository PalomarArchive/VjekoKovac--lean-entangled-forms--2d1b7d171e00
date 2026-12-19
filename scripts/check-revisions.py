"""Check the exact local dependency commits named by Lake's manifest."""
from pathlib import Path
import json
import subprocess

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / "lake-manifest.json").read_text())
for item in manifest["packages"]:
    name = item["name"]
    path = root / manifest["packagesDir"] / name
    rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if rev != item["rev"]:
        raise SystemExit(f"{name} has revision {rev}, expected {item['rev']}")
    print(name, rev)
print("All manifest revisions matched.")
