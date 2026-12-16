# Strict relative bubble growth and spin decay in the three-dimensional Ising model

**K. Hübner** · [k.a.huebner@web.de](mailto:k.a.huebner@web.de) · [ORCID 0009-0001-6425-9527](https://orcid.org/0009-0001-6425-9527)

[Read the paper (PDF)](manuscript/Strict-relative-bubble-growth.pdf) · [LaTeX source](manuscript/main.tex) · [Main Lean declarations](StrictIsing.lean#L227-L232) · [Prior work](PRIOR_ART.md)

**16 December 2026 · Revised preprint submitted to [Hexagon 2612.02410](https://hexagonmath.org/2612.02410)**

Section 1 compares our argument with [Wang's Theorem A](https://hexagonmath.org/2612.02303v1), posted before our first version on 15 December. Section 9 links to the [pinned Lean source](https://github.com/huebner21/cubic-ising-spin/tree/726a512e713573693def6a1eb59f802d83d1b5fa). The paper and source in `manuscript/` correspond to this revision. The Lean files match the checked revision `e148fee74e64` cited in Section 9. References to earlier working notes in Lean comments refer to that revision.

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

All five statements have no input hypotheses beyond the arguments and definitions of the mathematical properties. The proof uses the radial argument in Sections 5–7. See the [audited signatures and dependencies](checks/axioms.log).

**Scope.** The formal endpoint is the real supremum $K_\chi$ of the couplings with finite free susceptibility. [Bridge](StrictIsing/Bridge.lean) proves its identification from two phase estimates. The external proofs that the transition is nontrivial and that $K_\chi=K_c$ in the usual physical convention are discussed in [the guide](PROOF.md#interpreting-the-endpoint). The strict power bound gives no value for $K_c$ or the saving, and makes no assumption that a critical exponent exists.

## Review in this order

1. [Current proof and scope](PROOF.md), including the use of fixed-kernel rotational invariance for moving couplings.
2. [Finite currents and lattice gradient](LATTICE.md), [finite spherical probes](SPHERES.md) and [root declarations](StrictIsing.lean).
3. [Prior art](PRIOR_ART.md), including the comparison with Wang, Chang, Liu, Ma and Xu and the source credits for [Huang](third_party/Huang/README.md) and [Qiu](third_party/Qiu/README.md).
4. Section 8 of the [paper](manuscript/Strict-relative-bubble-growth.pdf) combines the main estimate with Theorem 2.11 of [Chang, Liu, Ma and Xu](https://hexagonmath.org/2612.02172v1). This conditional deduction lies outside the Lean verification. The main estimate is independent of that preprint.

## Reproduce the checks

The three finite checks test the one-bubble bound and two-pairing expansion, reflection comparisons and the four-colour Taylor expansion. Python 3.9 or later with its standard library suffices to reproduce them, verify the paper files and check the recorded audit. Run from the repository root.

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

The [build record](checks/original.log) records the development history. Its final entry describes the Lean checks for this paper. Earlier counts include exploratory controls that are outside this release. A fresh network installation was not tested. An axiom audit detects extra logical assumptions used as axioms. Mathematical hypotheses of a conditional statement remain visible in its type.

## Provenance

K. Hübner directed this research and has checked and understood parts of it. OpenAI Codex was used extensively to develop arguments, implement and adapt Lean code, compare prior work, and draft and revise the paper. The text is primarily AI-generated. The Lean audit concerns the formal statements. Independent review of the mathematics and of the correspondence with the paper remains important.
