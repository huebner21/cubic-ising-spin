# Cubic Ising spin decay

**Research draft · 15 December 2026 · Partial Lean formalisation**

Can the critical two-point function of the zero-field nearest-neighbour Ising ferromagnet on $\mathbb Z^3$ be bounded by $C(1+|x|)^{-1-\varepsilon}$ for some $\varepsilon>0$? The [manuscript](manuscript/Spin.md) proposes a proof via the stronger uniform relative bubble estimate. **An unconditional machine-checked proof is still open.** No new numerical value or arithmetic classification of $K_c$ follows.

## Review in this order

1. [Current proof status](FRONTIER.md) gives the six remaining inputs, the Gaussian normalization check and a paper construction of the geometric test.
2. [The root Lean file](StrictIsing.lean) and [audit log](checks/axioms.log) give the precise statements of `StrictIsing.Cubic.relative_from_estimates` and `StrictIsing.Cubic.power_from_estimates`. Both are implications. The older five-input statements are retained.
3. [Prior art](PRIOR_ART.md) identifies the dependence on Qiu and Huang, including Huang's earlier partial Lean formalisation. Priority is unconfirmed.
4. [Initial validation](VALIDATION.md) records the first reduction, the two-frequency proof of spectral rigidity and the original direct test.
5. [Original manuscript PDF](manuscript/Cubic_Ising_Spin_Decay.pdf), [spin proof](manuscript/Spin.md) and [current estimate](manuscript/Current.md) contain the paper argument. The manuscript directory preserves the earlier review package. See the current proof status above for Lean coverage. The energy and coupling applications have not been formalised here.

### What changed in the second package

The [free-state reflection inequality](StrictIsing/Reflect.lean) and [six-spin estimate](StrictIsing/Six.lean) are proved for the model. The last [signed-test construction](StrictIsing/Newton.lean) is reduced to geometry, given the current input. The [spatial family](StrictIsing/Spatial.lean) is constructed from the lattice under comparison and a local gradient hypothesis. The [spectral reduction](StrictIsing/Continuum.lean) now uses the cosine integrals of these same spatial limits. The gradient estimate, shell bound, Gaussian test limits, line representations and geometric construction all need further work, as do the earlier threshold, comparison and current inputs.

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

The [build record](checks/original.log) covers both packages. The first package used three local checks. The first compiled modules against selected upstream declarations. The second combined the selected sources in a single process. Finally, Lake built the original upstream dependencies and Lean recompiled all model-dependent files and the root module against their original imports. The four Mathlib-only modules were reused in that run. Both theorem signatures and every axiom list matched byte for byte. The original-import run used the locally pinned checkout and direct Lean invocations. The second package compiled all added modules against their original imports and ran the combined proof again. Its four top-level types and 174 axiom lists agreed byte for byte. A fresh network installation was not tested.

All 174 audited declarations reported only `propext`, `Classical.choice` and `Quot.sound`. An axiom audit describes proof dependencies. The assumptions of a conditional theorem remain visible in its type.

The manuscript and formalisation were developed with AI assistance. This package is intended for independent review.
