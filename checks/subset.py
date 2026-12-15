"""Generate a small build of pinned upstream declarations, leaving all proofs intact."""
from pathlib import Path
import sys

upstream = Path(sys.argv[1]) / "IsingModel"
ambient = upstream / "AmbientLattice"
out = Path(".lake/quick")
(out / "StrictIsing").mkdir(parents=True, exist_ok=True)
parts = [
    "import IsingModel." + name
    for name in [
        "Lattice", "AmbientLattice.Defs.Correlation", "InfiniteVolume.MonotoneBeta",
        "BetaDerivative", "FieldDerivative", "Inequalities.MonotonicityExtremal",
        "PartitionFunctionIso", "Inequalities.Lebowitz.Cor435"
    ]
]
for module in ("Exhaustion", "Monotonicity/AmbientSubgraph", "Monotonicity/ExtensionGraph",
               "Monotonicity/EdgeSiteSums", "Monotonicity/Factoring", "Monotonicity/Volume",
               "CorrelationInfinite/Basic", "CorrelationInfinite/Bounds",
               "MagnetizationInfiniteEmptyTrivial", "BetaDerivative"):
    source = (ambient / (module + ".lean")).read_text()
    parts.extend(["section", *[s for s in source.splitlines() if not s.startswith("import ")], "end"])
mag = (ambient / "MagnetizationAlongExhaustion.lean").read_text()
parts.extend(["namespace IsingModel.Ambient", "variable {V : Type*} [DecidableEq V]",
              mag[mag.index("theorem correlationΛ_monotone_beta"):mag.index("/-! ## J-direction monotonicity at infinite volume")],
              "end IsingModel.Ambient"])
boxes = (upstream / "Concrete/CubicExhaustion.lean").read_text()
parts.extend([boxes[boxes.index("namespace IsingModel"):boxes.index("/-! ## `Exhaustion.shift`")],
              "end Ambient", "end IsingModel", ""])
(out / "Subset.lean").write_text("\n".join(parts))
model = Path("StrictIsing/Model.lean").read_text()
(out / "StrictIsing/Model.lean").write_text("import Subset\n" + model[model.index("import StrictIsing.Selection"):])

shifts = ["import Subset"]
for module in ("AmbientLattice/CorrelationInfinite/ExhaustionIndependence",
               "TranslationInvariance/Core", "TranslationInvariance/Finset",
               "TranslationInvariance/Shift", "TranslationInvariance/ConfigEquiv",
               "TranslationInvariance/FiniteVolume", "TranslationInvariance/InfiniteCorrelation"):
    source = (upstream / (module + ".lean")).read_text()
    shifts.extend(["section", *[s for s in source.splitlines() if not s.startswith("import ")], "end"])
(out / "ShiftSubset.lean").write_text("\n".join(shifts) + "\n")

# Assemble a second proof check in one Lean process for low-memory systems.
modules = ["Current", "Selection", "Spectral", "Test", "Model", "CubicCurrent",
           "Decay", "Power", "SameScale", "Reduction", "Geometry", "Lebowitz",
           "Probe", "Six", "Reflect", "Quadrature", "Linear", "Anchors", "PhysicalTest",
           "Newton", "Spatial", "Compact", "Shells", "Positive", "Amplitude", "Duality", "Continuum"]
files = [out / "Subset.lean", out / "ShiftSubset.lean"]
files.extend(Path("StrictIsing") / (name + ".lean") for name in modules)
files.extend([Path("StrictIsing.lean"), Path("checks/Audit.lean")])
imports, body = [], []
for f in files:
    lines = f.read_text().splitlines()
    for line in lines:
        if line.startswith("import Mathlib.") or (f == files[0] and line.startswith("import ")):
            if line not in imports:
                imports.append(line)
    body.extend(["section", *[s for s in lines if not s.startswith("import ")]])
    if f.stem not in ("Current", "Selection", "Spectral", "Compact", "Shells", "Positive") and "noncomputable section" in lines:
        body.append("end")
    body.append("end")
(out / "Combined.lean").write_text("\n".join(imports + body) + "\n")
