# Priority review for the proposed relative bubble estimate

**Search cut-off 15 December 2026.** This is a targeted literature comparison. It cannot certify priority. The manuscript and the formalisation are research drafts. The results used from recent preprints require independent scrutiny.

## Claim tested

For the nearest-neighbour zero-field ferromagnet on $\mathbb Z^3$ with the free infinite-volume state, write $B_R=\sum_{\|x\|_\infty\le R}G_K(x)^2$. The question is whether a single $C<\infty$ and a single $0<\delta<1$ give
$$
B_R(K)/B_r(K)\le C(R/r)^{1-\delta},\qquad 0\le K\le K_c,\quad 1\le r\le R.
$$
This is stronger than a one-scale upper bound. Even a strict bound at $r=1$ leaves the denominator at larger $r$ uncontrolled. The consequence for $\eta$ concerns the critical two-point function, without postulating an exponent.

## Primary comparisons

| Source | Relevant result | Boundary of overlap |
|---|---|---|
| [Aizenman and Duminil-Copin, *Marginal triviality*, §5 and Appendix A](https://arxiv.org/pdf/1912.07973#page=24) | Reflection comparisons, sliding-scale infrared control, and two-visit estimates. | The non-strict benchmark has power one for the ratio in three dimensions. For $K\ge K_c/2$ the factor $1/K$ in (5.24) is bounded. For these couplings bound each exterior two-point value at radius $s\ge r$ by a constant times $X_r/(r^2s)$ using (5.24) and spin comparisons. Sum its square on shells and use $X_r^2\le |Q_r|B_r$. For smaller couplings, use the finite susceptibility at $K_c/2$, monotonicity and $B_r\ge 1$. Their main triviality theorem concerns four dimensions. |
| [Duminil-Copin and Panis, Theorem 1.3](https://arxiv.org/pdf/2404.05700#page=5) | A lower bound on the critical two-point function implying $\eta\le 1/2$ in dimension three if the exponent exists. | The proposed spin upper bound would give the other direction, $\eta>0$. |
| [Zhongpu Qiu, §§2–4](https://arxiv.org/pdf/2611.35889#page=8) | Rotational invariance of two-point scaling limits. The two sets of mirrors, derivative estimates, Fourier shells and line representations are central here. | These ingredients are prior work. The proposed argument seeks one extremal covariance on a family closed under dilation. It makes no claim to a new general rotational-invariance theorem. |
| [Tzu Chen Huang, Hexagon 2612.01421v1, §§3–5](https://hexagonmath.org/pdf/2612.01421#page=5) and [indexed abstract](https://aixiv.online/abs/2612.04163) | A four-colour inequality, a one-bubble bound and a negative fourth cumulant on selected dyadic scales of the critical model. | The finite mechanism and selected-scale non-Gaussianity are Huang's. The draft uses a weaker constant and needs the finite inequality **on the sequence realizing the extremum**, with varying subcritical couplings. Two unrelated nonempty sets of scales need never meet. |
| [Huang's companion release](https://github.com/tzu-chen/ising-fourth-cumulant/tree/25d4b98ded2f2e8093a53fb0a7ac6d5cbd1ff416) and [Lean proof guide](https://github.com/tzu-chen/ising-fourth-cumulant/blob/25d4b98ded2f2e8093a53fb0a7ac6d5cbd1ff416/lean/README.md) | The release reports switching, free limits, the quadratic comparison for every finite labelled total, and the fixed-total transport step. | Read the release documentation and the preprint's formalisation statement. The release excludes the full one-bubble theorem. It uses Lean 4.35.0, while the [cubic library used here](https://github.com/phasetr/ising-model/tree/bb1a2dd19c8b70f33201daf130729ddb4790b66f) pins 4.29.0. No automatic transfer of theorems between representations was assumed. The companion build was not rerun here. |
| [Pei, *Polynomial one-arm decay*](https://arxiv.org/abs/2612.12311) | Polynomial bounds on the critical FK-Ising one-arm probability and related quantities. | The stated one-arm result does not supply the strict relative bubble exponent. |
| [Duminil-Copin and Tassion, sharpness](https://arxiv.org/abs/1502.03050) | Finite susceptibility below the ferromagnetic transition. | For the formal reduction the susceptibility threshold is used directly. Identification with other definitions of criticality is separate. |

The free-covariance obstruction also has a long history. The [massless Jost–Schroer theorem of Pohlmeyer](https://doi.org/10.1007/BF01661574) is a conceptual predecessor. The citation was checked through secondary bibliographic sources. [Rosten's fixed-point argument](https://arxiv.org/abs/1005.4680) explicitly assumes properties of a renormalisation group flow. Neither theorem is invoked in the proof. A lattice subsequence with a prescribed covariance has not thereby been shown to furnish the full relativistic field theory or fixed point required by those arguments.

## Assessment

The candidate contribution is the combination of relative-bubble record scales, a maximum over the dilation family, line rigidity, and a contradiction using collinear fixed marks at the maximizing scales. [The direct test](VALIDATION.md) avoids an extra four-point compactness argument. Its individual tools, including logarithmic cutoffs and harmonicity of the Newton kernel, are classical.

Searches covered arXiv, Hexagon, aiXiv, GitHub and general bibliographic results using combinations of three-dimensional Ising, positive or strictly positive anomalous dimension, strict spin decay, relative bubble diagram, non-Gaussian limit, one-bubble, reflection positivity, zero-mass fields and the names of the closest authors. The primary papers of Qiu and Huang were checked against locally available full-text copies. No earlier proof of the displayed uniform estimate was identified in the sources reviewed. Very recent papers may be absent from indexes. Unpublished work and equivalent formulations under different terminology remain possible. The result should be treated as a proposal for expert review.

## Follow-up check for the second Lean package

The new reflection and moment lemmas implement known mathematics. [Aizenman and Duminil-Copin, equation (6.44)](https://arxiv.org/pdf/1912.07973#page=42) explicitly give the upper comparison with the sum over Wick pairings and point to Aizenman's Proposition 12.1. On six sites the comparison gives $15m^3$. The [formal bound](StrictIsing/Six.lean) of $51m^3$ is deliberately weaker. It uses [the upstream inductive inequality](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Inequalities/Lebowitz/Cor435.lean) to avoid a dependence on a formal current representation in this step.

[Biskup's lectures, §5.1](https://arxiv.org/pdf/math-ph/0610025#page=38) discuss site reflection, conditional independence and reflected Cauchy–Schwarz. [Biskup, Chayes and Nussinov, Lemma 6.1](https://web.ma.utexas.edu/mp_arc/c/03/03-445.pdf#page=24) give an application on a torus. [Reflect](StrictIsing/Reflect.lean) works on mirror-invariant finite free sets and passes to the prescribed infinite-volume state by exhaustion independence. The use of repeated marks for the disconnected terms is a specialization of the same inequality.

Additional searches covered six-point Ising bounds, reflection through sites, critical non-Gaussianity and strict positivity of the three-dimensional anomalous dimension. The formal compactness, cosine integration, Gaussian normalization and direct signed tests in [the second package](FRONTIER.md) refine the proof obligations. This review found no basis for a priority claim about those individual methods or for describing the strict exponent as established.
