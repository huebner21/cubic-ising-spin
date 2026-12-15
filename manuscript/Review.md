# Review priorities and related work

**15 December 2026 · Research status**

The central proposed result is the uniform relative bubble estimate [Spin, (1)](Spin.md). The strict power improvement for the spin row is an immediate corollary. The manuscript is AI-generated, has undergone internal checks and has no independent external validation or Lean proof. I found no earlier proof of this precise result in a targeted literature search. That search cannot certify priority.

## Nearby results

* [Aizenman and Duminil-Copin, Marginal triviality of the scaling limits of critical 4D Ising and $\phi^4$ models](https://arxiv.org/abs/1912.07973) give spin comparisons, transfer representations and a sliding-scale infrared bound. Their equation (5.24) yields the non-strict power $B_R/B_r\lesssim R/r$ here, by shell counting and Cauchy–Schwarz. The proof in [Spin](Spin.md) selects its scales directly using subcritical finiteness.
* [Duminil-Copin and Panis, New lower bounds for the (near) critical Ising and $\phi^4$ models' two-point functions](https://arxiv.org/abs/2404.05700) give the opposite bound $\eta\le1/2$ if the exponent exists. Their Theorem 1.3 enters the sharp-length and energy applications.
* [Zhongpu Qiu, Universal rotational invariance of two-point functions in cubic lattice models](https://arxiv.org/abs/2611.35889) establishes rotational invariance of two-point tangents in its stated setting. The two sets of mirrors, the control of directional differences, the Fourier shell construction and the Stieltjes representation are closely related to §§2–4 of that preprint. The proof here asks only for the shape of one extremizing limit and uses equality in a line integral bound.
* [Tzu Chen Huang, A one-bubble inequality and non-Gaussian limits of the critical three-dimensional Ising model](https://hexagonmath.org/pdf/2612.01421) proves a four-colour inequality and obtains non-Gaussian limits along selected scales. The fixed-total comparison and its application in [Current](Current.md) are adaptations of that work. The finite inequality is needed on the particular sequence realizing the spectral maximum. The identification is Hexagon 2612.01421v1, also [indexed by aiXiv](https://aixiv.online/abs/2612.04163).
* [Aizenman and Fernández, On the critical behavior of the magnetization in high-dimensional Ising models](https://webspace.science.uu.nl/~ferna107/papers/_86_Aiz_Fern_highd.pdf#page=39) supply the precursor of the mixed-response estimate. [Duminil-Copin and Tassion, A new proof of the sharpness of the phase transition](https://arxiv.org/abs/1502.03050) supply the finite-set criterion. The proposed rate concerns the radii of these tests. The exponential cost of exact spin enumeration remains.

## Where a referee can challenge the proof

1. Does (4) of [Spin](Spin.md) survive both arbitrary fixed dilations and the diagonal choice of a realizing sequence? In particular, check the vanishing mass near zero and positivity after taking limits.
2. Does the maximum over the family occur away from zero momentum? Check the integrable Fourier majorant, restriction to nonzero transverse frequency and propagation using both kinds of mirror.
3. At the maximizing limit, verify that the four-colour lower bound and the reflected six-spin upper bound use exactly the same normalization and scales. This is the central contradiction. Only the two-point limits are assumed at this stage.
4. For the energy application, check both the near and distant terms in [Energy, (3)](Energy.md). A strict gain in the spin exponent leaves a positive power of distance on the energy sum. The exact value of $K_c$ and the divergence of its specific heat remain unresolved here.
