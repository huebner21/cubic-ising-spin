"""Assemble the local modules for a second Lean check against the original upstream imports."""
from pathlib import Path
from graphlib import TopologicalSorter

out = Path(".lake/quick")
(out / "StrictIsing").mkdir(parents=True, exist_ok=True)
separate = {"Huang", "QiuBase", "QiuMid", "QiuTail", "QiuEnd"}
sources = {p.stem: p.read_text().splitlines() for p in Path("StrictIsing").glob("*.lean")
           if p.stem not in separate}
graph = TopologicalSorter()
for name in sorted(sources):
    graph.add(name, *(s.split(".")[1] for s in sources[name] if s.startswith("import StrictIsing.")
                      and s.split(".")[1] not in separate))
files = [Path("StrictIsing") / (name + ".lean") for name in graph.static_order()]
files.extend([Path("StrictIsing.lean"), Path("checks/Audit.lean")])
imports, body = ["import StrictIsing.Huang", "import StrictIsing.QiuEnd"], []
for f in files:
    lines = f.read_text().splitlines()
    for line in lines:
        if line.startswith(("import Mathlib.", "import IsingModel.")) and line not in imports:
            imports.append(line)
    body.extend(["section", "-- " + str(f), *[s for s in lines if not s.startswith("import ")]])
    if "noncomputable section" in lines and "end" not in lines:
        body.append("end")
    body.append("end")
(out / "Combined.lean").write_text("\n".join(imports + body) + "\n")
