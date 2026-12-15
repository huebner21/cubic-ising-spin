# Strict relative bubble growth and spin decay on the cubic lattice

**K. Hübner** · [k.a.huebner@web.de](mailto:k.a.huebner@web.de) · [ORCID 0009-0001-6425-9527](https://orcid.org/0009-0001-6425-9527)

Research version for independent review · 15 December 2026 · Developed with AI assistance

## Statement and scope

Take spins in $\{-1,1\}$ with finite free-box weights
$$
 \exp\left(K\sum_{\{x,y\}\subset\Lambda,\ \|x-y\|_1=1}\sigma_x\sigma_y\right).
$$
Each unoriented bond occurs once. The external field is zero. Write $G_K(x)$ for the free infinite-volume expectation of $\sigma_0\sigma_x$, with $G_K(0)=1$. Set
$$
 Q_R=[-R,R]^3\cap\mathbb Z^3,\quad B_R(K)=\sum_{x\in Q_R}G_K(x)^2,\quad
 X_R(K)=\sum_{x\in Q_R}G_K(x),\quad K_\chi=\sup\{k\ge0:\sum_x G_k(x)<\infty\}.
$$
[Model](StrictIsing/Model.lean) fixes the graph, exhaustion, unit interaction and inverse temperature. [Decay](StrictIsing/Decay.lean) uses the **real** supremum. The root declarations below are in `StrictIsing.Cubic`.

**Theorem 1** (`relative_free`). There are $C>0$ and $0<\delta<1$ such that simultaneously for $0\le K\le K_\chi$ and integers $1\le r\le R$,
$$
 B_R(K)\le C(R/r)^{1-\delta}B_r(K).
$$

**Theorem 2** (`power_free`). There are $D>0$ and $0<\eta_*<1/2$ such that for every $0\le K\le K_\chi$, every integer $r\ge1$ and every $\|x\|_\infty\ge r$,
$$
 r^{1+\eta_*}G_K(x)\le D,\qquad X_r(K)\le D r^{2-\eta_*}.
$$
Indeed $B_1\le27$. The spatial comparison gives $r^3G_K(x)^2\le27 B_r$, and Cauchy–Schwarz bounds $X_r^2$ by $|Q_r|B_r$. Take $\eta_*=\delta/2$. See [Power](StrictIsing/Power.lean). If a critical exponent exists in the sense $G_{K_\chi}(x)=\|x\|^{-1-\eta+o(1)}$, it follows that $\eta\ge\eta_*>0$. Neither existence of that exponent nor a numerical value for the improvement is asserted.

### Interpreting the endpoint

The two Lean conclusions use no phase-boundary assumptions. A real supremum in Lean defaults to zero on a set unbounded above. The proof covers that branch using the independent state. Consequently the formal conclusions **alone** do not certify a nontrivial transition. The identification with the customary magnetization threshold $0<K_c<\infty$ uses the following external results.

* By [Duminil-Copin and Tassion, Theorem 2.1](https://arxiv.org/pdf/1502.03050#page=9), the susceptibility is finite below $K_c$.
* At $K>K_c$ the plus magnetization $m_+$ is positive. By [Raoufi, Theorem 1](https://arxiv.org/pdf/1710.07608#page=3), the invariant free state on this amenable transitive lattice is a mixture of plus and minus states. Spin flip makes their pair correlations equal. Positive association in the plus state then gives $G_K(x)\ge m_+^2$ for every $x$. Hence the susceptibility is infinite.
* The high-temperature and Peierls bounds give nontriviality. [Bridge](StrictIsing/Bridge.lean) proves that the two phase estimates imply $K_\chi=K_c$, irrespective of summability at equality. The model-specific proofs of these external facts are outside the Lean development.

Here are explicit nontriviality checks on paper. In the zero-field high-temperature expansion put $v=\tanh K$. Every graph with odd sites $0,x$ for $x\ne0$ contains a simple path joining them. Select one deterministically and remove its edges. The remainder is even, and the original graph is recovered from the path and the remainder. Dropping disjointness in the resulting upper bound cancels the even partition sum. Summing over endpoints gives
$
 \sum_x G_K(x)\le 1+\sum_{n\ge1}6\cdot5^{n-1}v^n
 =1+\frac{6v}{1-5v}\quad(5v<1).
$
This first holds uniformly for finite boxes, then for every finite partial sum in the free limit.

At low temperature take the plus boundary of a cube. By ferromagnetic monotonicity we may delete all vertical couplings for a lower bound on the center magnetization. In the central plane a negative center forces a surrounding contour of disagreeing bonds. Flipping the interior gives probability at most $e^{-2Kn}$ for a fixed contour of length $n$. There are at most $2n\,3^{n-1}$ choices, by an edge crossing the positive horizontal ray, its direction, and the successive nonbacktracking steps. Thus at $K=2$ the probability is bounded by $\sum_{n\ge4}2n\,3^{n-1}e^{-4n}<1/2$ uniformly in the box. See [Friedli and Velenik, Chapter 3](https://unige.ch/math/folks/velenik/smbook/Ising_Model.pdf#page=34) for the contour argument. Together with the free-state comparison above this bounds the summability set from above. These elementary checks only establish a nondegenerate endpoint.

## From failure to a spatial limit

For the lattice estimates used here, see [LATTICE](LATTICE.md). Write $G=G_K$. If Theorem 1 fails, [Selection](StrictIsing/Selection.lean) first moves violations to $K<K_\chi$ by left continuity at the threshold. For $\delta_j\downarrow0$ choose violations with increasingly large prefactors. At each such coupling maximize $B_s/s^{1-\delta_j}$ for integer $s$ at least the lower violating radius. The bubble stays bounded at fixed subcritical coupling, so a maximum exists. The coarse bound $B_s/B_r\le730(s/r)^3$ makes the ratio of the maximizing radius $R_j$ to the initial radius tend to infinity. With $h_j^2=B_{R_j}/R_j^3$ we obtain
$$
 R_j\to\infty,\qquad \limsup_j\frac{B_{\lfloor aR_j\rfloor}(K_j)}{R_j^3 h_j^2}\le a
 \quad(a>0). \tag{1}
$$
This inequality holds for every fixed $a$ on one sequence. The later family `BubbleScales` permits real $R_j$, positive $h_j$ and just the upper inequality (1), with $0\le K_j<K_\chi$. Only the initial selection needs equality at $a=1$.

The spatial comparisons and the one-step [gradient bound](StrictIsing/Gradient.lean) give local compactness of $G_{K_j}(\lfloor R_j x\rfloor)/h_j$ away from the origin. [Spatial](StrictIsing/Spatial.lean) handles the discontinuous grid samples explicitly. The family of all resulting continuous profiles is compact in the compact-open topology, by diagonal realization and (1). Its members satisfy $0\le f(x)\le21/\|x\|_\infty$, and $t f(t\,\cdot)$ belongs to the family for every $t>0$. The initial normalization gives mass outside the inner half box. Spatial comparison forces $f(x)\ge1/9$ for $0<\|x\|_\infty\le1/12$ for one such limit (`spatial_obstruction`).

## A fixed-kernel theorem suffices for moving couplings

We need rotational invariance of this nonzero limit. [Qiu's Theorem B(ii)](https://arxiv.org/pdf/2611.35889#page=5) applies to a single kernel. Direct substitution of $K_j$ into an asymptotic assertion for fixed $K$ would leave a quantifier gap. We use its abstract version on an entire compact convex set.

Let $u_k(z)=G_k(2z)$ for $0<k<K_\chi$, let $S$ be the convex hull of these kernels and $H$ its closure in $[0,1]^{\mathbb Z^3}$. They are normalized at zero, invariant under signed permutations and positive definite, and obey reflection positivity in the two site planes $z_0=0$ and $z_0=z_1$ and the bond plane $z_0=1/2$. Doubling turns the last into the original site plane at coordinate one. These conditions are closed finite tests. [KernelGram](StrictIsing/KernelGram.lean), [KernelSymm](StrictIsing/KernelSymm.lean), [KernelClosure](StrictIsing/KernelClosure.lean) and [QiuForms](StrictIsing/QiuForms.lean) also handle arbitrary indexed forms with repeated points.

Fix two nonzero points $x,y$ of equal Euclidean norm and $\varepsilon>0$. Put $M_j(g)=\sum_{z\in Q_{\lfloor R_j\rfloor}}g(z)$ and $\Delta_j g=g(\lfloor R_j x/2\rfloor)-g(\lfloor R_j y/2\rfloor)$. For every fixed $g\in H$, eventually
$$
 R_j^3|\Delta_j g|\le \varepsilon M_j(g). \tag{2}
$$
[QiuScale](StrictIsing/QiuScale.lean) matches the integer scale and the rotation taking $x/2$ to $y/2$. [Normalize](StrictIsing/Normalize.lean) absorbs the ratio of real to integer scales by starting with tolerance $\varepsilon/8$.

The sets where (2) holds for all $j\ge N$ are closed and cover $H$. By Baire one has nonempty relative interior. By density choose $g\in S$ in that interior. Continuity of interpolation and compactness of the product cube give one $0<t\le1$ such that $(1-t)g+t u$ stays in that interior for **every** $u\in S$. Thus (2) applies simultaneously to $g$ and all these mixtures beyond a single index. This is [uniform_patch](StrictIsing/Baire.lean).

A finite mixture $g$ has bounded $M_j(g)$. For a nonzero limiting profile the $K_j$ are eventually positive. Write $u=u_{K_j}$. The diagonal term, (1) at $a=1$ and Cauchy–Schwarz yield eventually
$$
 R_j^3 h_j\ge R_j/2,\qquad M_j(u)\le X_{\lfloor R_j\rfloor}(K_j)\le8R_j^3 h_j.
$$
Apply the triangle inequality to the two estimates (2). The bound on $R_j^3t|\Delta_j u|$ is $\varepsilon(2(1-t)M_j(g)+t M_j(u))$. For large $j$, $M_j(g)\le t R_j^3 h_j$, so $|\Delta_j u|/h_j\le10\varepsilon$. The doubled grid has the same limit by local uniform convergence. Letting $\varepsilon$ decrease proves radiality. See [Mixture](StrictIsing/Mixture.lean), [DoubleGrid](StrictIsing/DoubleGrid.lean) and [Angular](StrictIsing/Angular.lean).

## Zero transverse frequency forces a Coulomb profile

Write $f(x)=F(|x|^2)$ with Euclidean length $|x|$. Restriction to an axis gives continuity, nonnegativity and monotone decrease of $F$ on $(0,\infty)$, and $F(s)\to0$ at infinity. Fix $0<a<c$ and $b=(a+c)/2$. Across the coordinate plane use identical transverse sites at heights $a/2,c/2$ with opposite weights. [Transverse](StrictIsing/Transverse.lean) takes the limit of finite lattice forms. The reflected separations stay positive. Thus the following function on $\mathbb R^2$ is positive definite
$$
 H(u)=F(a^2+|u|^2)-2F(b^2+|u|^2)+F(c^2+|u|^2).
$$
The individual layers can have infinite integral. For $0<A<B$, polar coordinates and subtraction on a finite interval give
$$
 \int_{\mathbb R^2}\big(F(A+|u|^2)-F(B+|u|^2)\big)\,du
 =\pi\int_A^B F(s)\,ds.
$$
The difference is nonnegative, and the translated upper interval has fixed length and vanishing integral. Applying this twice gives absolute integrability of $H$ ([PolarMass](StrictIsing/PolarMass.lean)). An integrable continuous positive definite kernel has nonnegative integral. [PlaneMass](StrictIsing/PlaneMass.lean) proves this directly by integrating finite forms and taking expanding windows. Therefore
$$
 0\le\int H=\pi\left(\int_{a^2}^{b^2}F-\int_{b^2}^{c^2}F\right).
$$
The primitive $P(r)=\int_1^{r^2}F$ is midpoint concave. [Midpoint](StrictIsing/Midpoint.lean) compares secants and derivatives to conclude $rF(r^2)=P'(r)/2$ is nonincreasing.

This last function is bounded above by the spatial envelope and positive somewhere. Dilation towards zero now suffices. By compactness, along a subsequence $t f(t\,\cdot)$ converges as $t\downarrow0$ to a member of the same family. Multiplying its value at $x$ by $|x|$ gives the same positive supremum $A$ for every $x\ne0$. [Blowup](StrictIsing/Blowup.lean) and [Radial](StrictIsing/Radial.lean) realize the resulting Coulomb profile on one actual sequence satisfying (1). Stationarity gives uniform convergence of $G_{K_j}(x-y)/h_j$ to $A/(|x-y|/R_j)$ on every fixed compact band of positive scaled separations.

## Contradiction on that sequence

Define $J$ as half the sum of the three products of pair correlations minus half the four-spin moment. Keep the three marks $-\lfloor R_j\rfloor e_2,0,\lfloor R_j\rfloor e_2$ fixed and let $q_j(x)$ be $J/h_j^2$ for the remaining mark $x$, numbering coordinates from zero. The [current inequality](LATTICE.md) gives nonnegativity. On the core $\|x\|_\infty\le R_j/4$, $x_0\ge R_j/8$, it also gives eventually
$$
 q_j(x)\ge c_A=\frac{(A/24)^8}{8(2A)^4\,3}>0.
$$
Indeed use the observation cube of radius $\lfloor R_j\rfloor$ centered at $4\lfloor R_j\rfloor e_0$. Mark-to-cube scaled distances lie in $[1,12]$, yielding $A h_j/24\le G\le2A h_j$. Differences of two observation sites lie in $Q_{\lfloor 2R_j\rfloor}$. Equation (1) bounds the associated bubble by $3R_j^3 h_j^2$ eventually. The cube has at least $R_j^3$ sites. See [Geometry](StrictIsing/Geometry.lean) and [SameScale](StrictIsing/SameScale.lean).

Let $d_j(x)$ denote the larger scaled distance to the two outer marks. Off the marks and on $1/2\le d_j(x)\le L$, the current upper bound gives $q_j(x)\le8A^2/d_j(x)$. Take the [four finite signed probes](SPHERES.md) with cost at most $c_A/(32A^2)$. Their sum as measures is a unit mass in the core minus a terminal probability measure $\nu_j$, with $\sum_x\nu_j(x)/d_j(x)$ bounded by this cost. The total pairing with $q_j$ is therefore at least $3c_A/4$. All constants of the probes are fixed before the large-scale limit.

On the other hand, fix one probe $p$ and its reflection $\theta$. Its signed linear spin test has reflected square
$$
 S_j=\sum_{x,y}p(x)p(y)G_{K_j}(x-\theta y).
$$
The reflected distances are uniformly separated from zero and bounded after scaling. Exact Newton cancellation, rounding error and bounded variation give $S_j/h_j\to0$. The three marks are across the mirror. The reflected square of their product is a six-point moment of order $O(h_j^3)$ by [Six](StrictIsing/Six.lean), since the six sites have uniformly separated scaled positions. Reflected Cauchy–Schwarz makes the mixed four-spin pairing $o(h_j^2)$. Applied to each individual mark it gives a linear pairing $o(h_j)$, so the three disconnected contributions are also $o(h_j^2)$. Thus each probe paired with $q_j$ tends to zero by [PhysicalTest](StrictIsing/PhysicalTest.lean). Their sum contradicts the preceding positive bound. This proves `exclude_free` and then `radial_vanish`. The nonzero radial limit forced by failure of Theorem 1 cannot exist.

## Audit and attribution

* [The root module](StrictIsing.lean) assembles the proof. [The declaration audit](checks/Audit.lean) reports the types of the main results and the axioms used transitively. The older sufficient conditions involving `FourierInput` remain available. The final proof bypasses that package, using the abstract angular theorem and the transverse integral instead.
* The adapted Lean proofs by [Huang](third_party/Huang/README.md) and [Qiu](third_party/Qiu/README.md) are integral to this development. [PRIOR_ART](PRIOR_ART.md) distinguishes those contributions from the combination proposed here. Neither source author has endorsed this result.
* This argument does not evaluate $K_c$, determine its arithmetic nature, prove divergence of energy fluctuations, or prove other applications suggested in the earlier manuscript. The [build record](checks/original.log) describes the checks performed. Peer review and replication on another machine remain important.
