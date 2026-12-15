"""Replay the exact finite checks and validate the captured Lean audit."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
manuscript = root / "manuscript"
for line in (manuscript / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split(maxsplit=1)
    if hashlib.sha256((manuscript / name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Manuscript file changed: {name}")
print("Manuscript checksums match")
for script in [root / "checks/diagram.py", root / "checks/reflection.py",
               root / "checks/words.py", *sorted(manuscript.glob("*_check.py"))]:
    output = subprocess.check_output([sys.executable, "-B", script.name], cwd=script.parent)
    if output != script.with_suffix(".log").read_bytes():
        raise SystemExit(f"Output changed: {script.name}")
    print(f"{script.name} reproduced the exact log")
names = re.findall(r"^#print axioms (\S+)", (root / "checks/Audit.lean").read_text(), re.M)
log = (root / "checks/axioms.log").read_text()
if len(names) != 435 or len(set(names)) != len(names):
    raise SystemExit("Unexpected audit declaration count")
for name in names:
    if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" not in log:
        raise SystemExit(f"Missing or unexpected axioms: {name}")
print(f"Captured log has {len(names)} expected axiom lists. Run Lean for a fresh proof check.")
