#!/usr/bin/env bash
# Run from the repository root with Lean 4.29.0 and an upstream checkout.
set -euo pipefail
code="$(cd "$1" && pwd)"
out="$PWD/.lake/quick"
mkdir -p "$out/StrictIsing"
if [ -d "$code/.git" ]; then
  test "$(git -C "$code" rev-parse HEAD)" = bb1a2dd19c8b70f33201daf130729ddb4790b66f
fi
lean --version | grep 'version 4.29.0'
if [ -z "${UPSTREAM_LEAN_PATH:-}" ]; then
  (cd "$code" && lake build IsingModel.Lattice IsingModel.AmbientLattice.Defs.Correlation \
    IsingModel.InfiniteVolume.MonotoneBeta IsingModel.BetaDerivative IsingModel.FieldDerivative \
    IsingModel.Inequalities.MonotonicityExtremal IsingModel.PartitionFunctionIso \
    IsingModel.Inequalities.Lebowitz.Cor435)
  UPSTREAM_LEAN_PATH="$(cd "$code" && lake env printenv LEAN_PATH)"
fi
export LEAN_PATH="$out:$(python3 - "$code" "$UPSTREAM_LEAN_PATH" <<'PY'
from pathlib import Path
import os, sys
print(os.pathsep.join(str((Path(sys.argv[1]) / path).resolve())
                      for path in sys.argv[2].split(os.pathsep) if path))
PY
)"
python3 checks/subset.py "$code"
lean -j2 -DwarningAsError=true "$out/Combined.lean" > "$out/replay.log" || {
  cat "$out/replay.log"
  exit 1
}
diff -u checks/axioms.log "$out/replay.log"
echo "The combined proof and axiom checks agree with the module build."
