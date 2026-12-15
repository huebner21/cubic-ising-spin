# Cubic Ising spin decay

**Research draft · 15 December 2026 · Partial Lean formalisation**

Can the critical two-point function of the zero-field nearest-neighbour Ising ferromagnet on $\mathbb Z^3$ be bounded by $C(1+|x|)^{-1-\varepsilon}$ for some $\varepsilon>0$? The [manuscript](manuscript/Spin.md) proposes a proof via the stronger uniform relative bubble estimate. **An unconditional machine-checked proof is still open.** No new numerical value or arithmetic classification of $K_c$ follows.

## Review in this order

1. [Validation and remaining lemmas](VALIDATION.md) gives the status of each step, the two-frequency proof of spectral rigidity and a direct test of the final contradiction.
2. [Prior art](PRIOR_ART.md) identifies the dependence on Qiu and Huang, including Huang's earlier partial Lean formalisation. Priority is unconfirmed.
3. [Original manuscript PDF](manuscript/Cubic_Ising_Spin_Decay.pdf), [spin proof](manuscript/Spin.md) and [current estimate](manuscript/Current.md) contain the paper argument. The manuscript directory preserves the earlier review package, including its original status notes. The new validation document supersedes those notes on Lean coverage. The ancillary energy and coupling applications have not been formalised here.
4. [The root Lean file](StrictIsing.lean) and [audit log](checks/axioms.log) give the precise top-level statements. The main declarations are `StrictIsing.Cubic.relative_from_inputs` and `StrictIsing.Cubic.power_from_inputs`. Both are implications.

The development uses the actual free infinite-volume cubic correlations. It establishes their fixed-support limits, left continuity, translation invariance and a Lebowitz sign bound. It also checks record-scale selection, a spectral maximum and rigidity theorem, the conditional current estimate, observation geometry and the contradiction from reflected test estimates. The remaining inputs are positivity of the susceptibility threshold, a spatial comparison, the finite current representation, continuum spectral compactness with lattice realization, and the construction of the reflected tests. See [the precise obligations](VALIDATION.md#five-inputs-still-required-by-the-top-theorem).

## Reproduce the checks

Python 3 and its standard library suffice for the finite controls and the integrity check of the stored audit.

```sh
python3 -B checks/verify.py
```

The Lean project pins [Lean 4.29.0](lean-toolchain) and [phasetr/ising-model at bb1a2dd](https://github.com/phasetr/ising-model/tree/bb1a2dd19c8b70f33201daf130729ddb4790b66f). That revision pins Mathlib at `8a178386ffc0f5fef0b77738bb5449d50efeea95`. The following commands prepare the dependencies with Elan, Git and Lake.

```sh
lake update
lake exe cache get
```

The targeted replay used for this audit is

```sh
bash checks/replay.sh .lake/packages/ising-model
```

It builds the required finite-volume modules, then [selects upstream declarations](checks/subset.py) from the pinned sources, preserving their proof bodies. It assembles the selected upstream sources, local proofs and [audit](checks/Audit.lean) in `.lake/quick/Combined.lean`. Only module imports and scope boundaries are adjusted. No theorem is replaced by a hypothesis. The replay compares the resulting declaration types and axiom lists to [the recorded log](checks/axioms.log). A prebuilt dependency path may be supplied in `UPSTREAM_LEAN_PATH`. The local verification used this option.

For the conventional full import graph the commands are

```sh
lake build StrictIsing
lake env lean -DwarningAsError=true checks/Audit.lean
```

The [build record](checks/original.log) covers three local checks. The first compiled modules against selected upstream declarations. The second combined the selected sources in a single process. Finally, Lake built the original upstream dependencies and Lean recompiled all model-dependent files and the root module against their original imports. The four Mathlib-only modules were reused in that run. Both theorem signatures and every axiom list matched byte for byte. The original-import run used the locally pinned checkout and direct Lean invocations. A fresh network installation was not tested.

All 82 audited declarations reported only `propext`, `Classical.choice` and `Quot.sound`. An axiom audit describes proof dependencies. The assumptions of a conditional theorem remain visible in its type.

The manuscript and formalisation were developed with AI assistance. This package is intended for independent review.
