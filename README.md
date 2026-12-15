# Cubic Ising spin decay

**Research draft · 15 December 2026 · Partial Lean formalisation**

Can the critical two-point function of the zero-field nearest-neighbour Ising ferromagnet on $\mathbb Z^3$ be bounded by $C(1+|x|)^{-1-\varepsilon}$ for some $\varepsilon>0$? The [manuscript](manuscript/Spin.md) proposes a proof via the stronger uniform relative bubble estimate. **An unconditional machine-checked proof is still open.** No new numerical value or arithmetic classification of $K_c$ follows.

## Third verification package

**Proved for the model in Lean.** The finite random-current construction, fixed-mark infinite-volume one-bubble inequality, spatial comparison, one-step gradient estimate and compactness of the spatial family are now theorems. They apply to the free state. See [the precise statements and proof guide](LATTICE.md).

**Still conditional.** The [root module](StrictIsing.lean) gives `power_from_analysis` from two inputs. The [Fourier input](StrictIsing/Continuum.lean) requires shell estimates, transform tests and line representations. The [Newton input](StrictIsing/Newton.lean) requires signed grid tests. An alternative theorem `power_from_spheres` replaces that input with the existence of finite spherical quadratures with controlled geometry. The [construction on paper](SPHERES.md) and its [Lean reduction](StrictIsing/Spheres.lean) identify the remaining step. The proof does not identify the real susceptibility supremum with the physical critical coupling.

## Review in this order

1. [Current and gradient proofs](LATTICE.md) and [audit log](checks/axioms.log) give the main unconditional conclusions and remaining theorem parameters.
2. [Finite spherical argument](SPHERES.md) gives the new geometric route. [The earlier analysis](FRONTIER.md) gives the precise Fourier and Gaussian obligations and the first geometric route.
3. [Prior art](PRIOR_ART.md) and [attribution](third_party/Huang/README.md) document the use of Huang's fixed-total proof, related gradient estimates and the limitations of the novelty check.
4. [Initial validation](VALIDATION.md) records the first reduction and the spectral rigidity argument.
5. The preserved [manuscript PDF](manuscript/Cubic_Ising_Spin_Decay.pdf), [spin proof](manuscript/Spin.md) and [current estimate](manuscript/Current.md) contain the earlier paper argument. The energy and coupling applications have not been formalised here.

## Reproduce the checks

Python 3.9 or later and its standard library suffice for the finite controls and the integrity check of the stored audit.

```sh
python3 -B checks/verify.py
```

The Lean project pins [Lean 4.29.0](lean-toolchain) and [phasetr/ising-model at bb1a2dd](https://github.com/phasetr/ising-model/tree/bb1a2dd19c8b70f33201daf130729ddb4790b66f). That revision pins Mathlib at `8a178386ffc0f5fef0b77738bb5449d50efeea95`. The following commands prepare the dependencies with Elan, Git and Lake.

```sh
lake update
lake exe cache get
```

To replay the combined check, run

```sh
bash checks/replay.sh .lake/packages/ising-model
```

The script builds the upstream dependencies, compiles the port of Huang separately and [combines the other local proofs](checks/subset.py) in dependency order with the root module and [audit](checks/Audit.lean). It imports the original upstream modules and compares the resulting declaration types and axiom lists to [the recorded log](checks/axioms.log). A prebuilt dependency path may be supplied in `UPSTREAM_LEAN_PATH`.

For the conventional full import graph the commands are

```sh
lake build StrictIsing
lake env lean -DwarningAsError=true checks/Audit.lean
```

The [build record](checks/original.log) covers all three packages. Local verification used direct Lean invocations and the pinned prebuilt dependencies. Both the module build and the combined proof produced byte-identical logs for 17 signatures and 332 axiom lists. A fresh network installation was not tested.

Each audited declaration uses only `propext`, `Classical.choice` and `Quot.sound`. An axiom audit describes proof dependencies. The assumptions of a conditional theorem remain visible in its type.

The manuscript and formalisation were developed with AI assistance. This package is intended for independent review.
