# Cubic Ising spin decay

**K. Hübner** · [k.a.huebner@web.de](mailto:k.a.huebner@web.de) · [ORCID 0009-0001-6425-9527](https://orcid.org/0009-0001-6425-9527)

**Fourth verification package · 15 December 2026 · Research for independent review**

The [proof guide](PROOF.md) and [Lean proof](StrictIsing.lean) concern the free infinite-volume zero-field nearest-neighbour Ising ferromagnet on $\mathbb Z^3$. For $B_R(K)=\sum_{\|x\|_\infty\le R}G_K(x)^2$, the main estimate is
$$
 B_R(K)\le C(R/r)^{1-\delta}B_r(K)
 \quad(1\le r\le R,\ 0\le K\le K_\chi)
$$
for a single $C<\infty$ and $\delta\in(0,1)$. Consequently $G_K(x)=O(\|x\|_\infty^{-1-\eta_*})$ with some $\eta_*>0$ throughout that interval.

| Lean declaration in `StrictIsing.Cubic` | What it establishes |
|---|---|
| `newton_free` | Four signed finite grid probes with controlled reflected potential and terminal cost |
| `fixed_angular_free` | Angular convergence on the closed convex hull of doubled subcritical kernels |
| `radial_vanish` | Every radial profile in the family of normalized bubble limits vanishes |
| `relative_free` | Uniform strict relative bubble growth |
| `power_free` | Uniform strict two-point and box-susceptibility upper bounds |

All five statements have no input hypotheses beyond the arguments and definitions of the mathematical properties. The [older Fourier package](FRONTIER.md) is unnecessary for this proof. See the [audited signatures and dependencies](checks/axioms.log).

**Scope.** The formal endpoint is the real supremum $K_\chi$ of the couplings with finite free susceptibility. [Bridge](StrictIsing/Bridge.lean) proves its identification from two phase estimates. The external proofs that the transition is nontrivial and that $K_\chi=K_c$ in the usual physical convention are discussed in [the guide](PROOF.md#interpreting-the-endpoint). The strict power bound gives no value for $K_c$ or the saving, and makes no assumption that a critical exponent exists.

## Review in this order

1. [Current proof and scope](PROOF.md), including the use of fixed-kernel rotational invariance for moving couplings.
2. [Finite currents and lattice gradient](LATTICE.md), [finite spherical probes](SPHERES.md) and [root declarations](StrictIsing.lean).
3. [Prior art](PRIOR_ART.md), including the 15 December comparison and the source credits for [Huang](third_party/Huang/README.md) and [Qiu](third_party/Qiu/README.md).
4. [Initial validation](VALIDATION.md), [earlier conditional route](FRONTIER.md) and [original manuscript](manuscript/Spin.md) are historical. The [original PDF](manuscript/Cubic_Ising_Spin_Decay.pdf) predates the shorter radial argument. The energy and coupling applications in the historical material are outside the verified result.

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

The script builds the upstream dependencies, compiles the ports of Huang and Qiu separately and [combines the other local proofs](checks/subset.py) in dependency order with the root module and [audit](checks/Audit.lean). It imports the original upstream modules and compares the resulting declaration types and axiom lists to [the recorded log](checks/axioms.log). A prebuilt dependency path may be supplied in `UPSTREAM_LEAN_PATH`.

For the conventional full import graph the commands are

```sh
lake build StrictIsing
lake env lean -DwarningAsError=true checks/Audit.lean
```

The [build record](checks/original.log) describes the checks with pinned dependencies. A fresh network installation was not tested. An axiom audit detects extra logical assumptions used as axioms. Mathematical hypotheses of a conditional statement remain visible in its type.

This work was developed with AI assistance. The formal verification is separate from peer review, priority assessment and verification of the correspondence between the mathematical definitions and the physical model.
