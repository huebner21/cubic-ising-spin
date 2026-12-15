# Spin decay at the cubic Ising transition

**15 December 2026 · Research package for external review**

The central proposed result is a strictly positive power saving over the $1/r$ spin bound for the actual zero-field nearest-neighbour Ising model on $\mathbb Z^3$. Its strongest formulation compares the spin bubbles at any two radii. The proof uses the coordinate and diagonal mirrors in Qiu's preprint and the four-colour count in Huang's preprint. The proposed new step is to force an extremal two-point limit of Coulomb form and rule it out by testing the fourth cumulant on a line. See [review priorities and sources](Review.md).

If valid, the argument forces a strictly positive lower spin exponent correction, even without existence of an exact power law. In particular it excludes $\eta=0$ if $\eta$ exists. It gives no numerical lower bound on that exponent. The manuscript is AI-generated. Internal reviews and the supplied checks cannot replace independent mathematical validation. No priority claim, external submission or Lean verification of the new theorems is implied.

## Read the results

The 20-page reviewer copy is Cubic_Ising_Spin_Decay.pdf. Each chapter can also be read separately.

| PDF pages | Topic | Role |
|---|---|---|
| 2–6 | [Strict power improvement](Spin.md) | Main proof, including the compact family, spectral maximum and removable line |
| 7–9 | [Four colours](Current.md) | The finite-graph part through inequality (3) is enough for the main proof |
| 10–11 | [Mixed correlations](Switching.md) | Localization of an Aizenman–Fernández argument |
| 12–14 | [Approximating the critical coupling](Coupling.md) | Rate for exhaustive search, a single free cube per radius and a computable upper companion |
| 15–16 | [Energy fluctuations](Energy.md) | Divergence with a smaller distance weight and a power lower bound on the first moment |
| 17–18 | [Plane test](Plane.md) | Centered and one-sided affinity estimates, single polynomial and convergence guarantee |
| 19 | [Finite controls](Walsh.md) | Scope and limitations of the exact computations |
| 20 | [Review](Review.md) | Primary literature and challenges for a referee |

## What changes for the search for the critical point

For a single free cube of radius $R$, [Coupling, (5)](Coupling.md) specifies one integer polynomial. Its unique real root above one gives $e^{2\ell_R}$ with $\ell_R<K_c$. Together with a finite free row sum at that very root this gives a two-sided converging bracket. This qualitative construction and the explicit conservative upper endpoint in (7) are independent of the proposed strict exponent improvement. Its payoff is a better asymptotic error guarantee on the lower root,
$$
 0<K_c-\ell_R=O((\log R/R)^p),\qquad p=(2+\delta)/(3-\delta)>2/3.
$$
This is a power in the radius, with non-explicit constants. The computation can be exponential. The earlier numerical interval is unchanged. No fixed polynomial equation or arithmetic classification for $K_c$ follows from the sequence.

The specific-heat sum remains open. The proposed proof reaches the weight $(1+r)^{1-\delta}$. Section 4 of [Energy](Energy.md) spells out the missing quantitative improvement for the unweighted sum.

## Reproduce the controls

Run from the unpacked folder with standard-library Python 3.11 or later and assertions enabled.

~~~sh
python3 -IB walsh_check.py
python3 -IB switching_check.py
python3 -IB cube_check.py
shasum -a 256 -c SHA256SUMS
~~~

Compare each run with the matching log. In the cube log the final logarithm is for orientation only. The polynomial and signs at both rational endpoints are exact. No computation in this archive tests a continuum limit by simulation.

## Work checklist

- [x] DONE. Check the original Qiu and Huang arguments and identify which steps need a proof on a common sequence.
- [x] DONE. Give a scale selection argument with subcritical finite bubbles, prove the compactness and closure under rescaling, and derive the spectral maximum identity.
- [x] DONE. Use the same lattice sequence for a collinear lower bound and a reflected Laplacian upper bound. Remove the axis by a logarithmic cutoff.
- [x] DONE. Carry the proposed power gain into the energy problem and the finite critical-coupling estimators.
- [x] DONE. Perform internal adversarial reviews, make the nonnegative lower coefficient explicit in the four-colour lemma, and check the finite controls in exact arithmetic.
- [ ] Obtain independent specialist review of the analytic proof.
- [ ] Determine an explicit positive power or effective constants for the improved convergence rate.
- [ ] Resolve the unweighted critical covariance sum.
