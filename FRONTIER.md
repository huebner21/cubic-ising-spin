# What the extended proof checks

**15 December 2026 · historical second verification package**

> **Update for the third package.** [The current status](LATTICE.md) supersedes the first four rows below. Comparison, currents and the gradient are proved. The endpoint case is handled separately without proving positivity of the critical coupling. The Fourier and Newton rows remain open in Lean. See [the spherical alternative](SPHERES.md) for a new sufficient condition for the latter.

The [root file](StrictIsing.lean) gives two new implications, `relative_from_estimates` and `power_from_estimates`. Their conclusions concern the free zero-field nearest-neighbour Ising state on $\mathbb Z^3$ with each edge counted once, $J=1$ and $\beta=K$. The threshold $K_\chi$ is the supremum of nonnegative $K$ with finite susceptibility. All coordinates used for the Fourier norm below are Euclidean. Lattice boxes use the maximum norm.

**The strict exponent is still conditional.** The new argument replaces two large hypotheses in the [first reduction](VALIDATION.md) with more explicit obligations. The proof no longer takes a compact spectral family, a realizing Coulomb sequence or estimates on the reflected spin tests as inputs. The following six inputs remain. A row can contain several substantial mathematical lemmas.

| Input | Exact role | What remains to prove for the physical model |
|---|---|---|
| `0 < Kχ` | Select subcritical scales. | Positivity for the real supremum in [Decay](StrictIsing/Decay.lean). This includes control of the unbounded-set convention for a real supremum. |
| `Comparison` | Control near and distant spin pairs. | The spatial inequality in [Decay](StrictIsing/Decay.lean) below the threshold and, for `power_from_estimates`, at it. |
| `CurrentInput` | Force a nonzero deficit and give its pairing bounds. | Construct the finite four-current counting and visiting data of [Geometry](StrictIsing/Geometry.lean) and [Current](StrictIsing/Current.lean) for the actual finite boxes. |
| `GradientInput` | Supply one-step regularity. | For each admissible sequence and each nonzero $x$, find $d,C>0$ so that eventually every forward unit step within $R_n x+[-dR_n,dR_n]^3$ changes $G_{K_n}(0,z)/h_n$ by at most $C/R_n$. See [Spatial](StrictIsing/Spatial.lean). |
| `FourierInput` | Connect shell transforms to spatial limits and reflections. | Exhibit one collection of continuous compact cutoffs supported away from zero, the uniform shell bound below, the two Gaussian limits and the cubic symmetries and axial and diagonal Stieltjes representations for the resulting density. See [Continuum](StrictIsing/Continuum.lean). |
| `NewtonInput` | Supply signed grid weights for the last contradiction. | Prove the purely geometric construction in [Newton](StrictIsing/Newton.lean) for every positive sequence $R_n\to\infty$ and every cost tolerance. A paper construction follows below. |

The old implications remain available for comparison. The new route uses no assumed value of $K_c$, critical exponent or crossover exponent. Identifying $K_\chi$ with other definitions of criticality is separate.

## 1. The continuum argument

Write $B_r(K)=\sum_{\|z\|_\infty\le r}G_K(0,z)^2$. The [scale selection](StrictIsing/Selection.lean) produces normalized arrays in the event of failure of strict relative growth. More generally the family allows any $0\le K_n<K_\chi$, $R_n\to\infty$ and $h_n>0$ satisfying
$$
\limsup_n\frac{B_{\lfloor aR_n\rfloor}(K_n)}{R_n^3 h_n^2}\le a\qquad (a>0).
$$
A member of `spatialFamily` is a locally uniform limit on punctured space of $f_n(x)=G_{K_n}(0,\lfloor R_n x\rfloor)/h_n$. Floors are coordinatewise. The lattice samples can be discontinuous.

**Checked in Lean.** Under comparison and the one-step estimate above, [Spatial](StrictIsing/Spatial.lean) gives compactness of the entire family, including a diagonal choice of a realizing sequence. The proof controls every rational dilation and passes to all real dilations by monotonicity. For each fixed $d>0$, eventually $0\le f_n\le21/d$ on $\|x\|_\infty\ge d$. On the normalized record sequence, eventually $f_n\ge1/9$ on $0<\|x\|_\infty\le1/12$. Thus failure of the relative estimate produces a nonzero member. The family is closed under $f(x)\mapsto s f(sx)$ via $(R,h)\mapsto(sR,h/s)$. A spatial Coulomb member yields the two-moving-site estimate on every compact annulus by evaluating at $(y-z)/R_n$ and using translation invariance, including at $K=0$.

For a fixed family of cutoffs $\chi_k$ and a spatial limit $f$, define
$$
 I_k(f,p)=\int_{\mathbb R^3}\chi_k(x) f(x)\cos(p\cdot x)\,dx,\qquad
 F_f(p)=\sum_{k\in\mathbb Z} I_k(f,p),\qquad Q_f(p)=|p|^2 F_f(p).
$$
The sum defines the candidate density off zero. The [single-shell assumption](StrictIsing/Continuum.lean) is
$$
 |I_k(f,p)|\le C\,4^k\min\{1,(4^k |p|^2)^{-2}\}.
$$
The intended cutoffs form a dyadic partition. The formal hypotheses only ask for the properties actually used, including the transform tests below. An arbitrary collection of cutoffs is insufficient.

**Checked in Lean.** [Amplitude](StrictIsing/Amplitude.lean) proves continuity and integrable domination after cutting off, and simultaneous subsequence convergence on every shell. [Shells](StrictIsing/Shells.lean) proves continuity estimates for cosine integrals by domination and a two-sided summable majorant for the normalized shell series on each frequency neighborhood. This yields equicontinuity, boundedness and sequential closure. [Compact](StrictIsing/Compact.lean) turns these into compactness with continuous evaluation. [Positive](StrictIsing/Positive.lean) derives nonnegativity from the line representations, including a zero longitudinal frequency.

### Gaussian tests and their normalization

The two limits in [Duality](StrictIsing/Duality.lean) are **hypotheses**. Write $a_n(u)=\exp(-|u|^2/(n+1))$. They require
$$
 |p|^2\int s f(su)\,a_n(u)\cos(p\cdot u)\,du\ \longrightarrow\ Q_f(p/s)
 \quad(s>0,\ p\ne0)
$$
and, for every $x\ne0$, a map $T_x$ into punctured frequency space such that
$$
 \int Q_f(T_x u)\frac{a_n(u)\cos u_1}{(2\pi)^3|u|^2}\,du
 \ \longrightarrow\ |x|f(x).
$$
These are ordinary Lebesgue integrals. The values assigned at the origin are immaterial. The quantifiers in Lean only require the displayed limit for a fixed map at each $x$.

**Paper check.** With the convention $\widehat f(p)=\int e^{-ip\cdot x}f(x)\,dx$, the transform of $s f(s\,\cdot)$ is $s^{-2}F_f(p/s)$. In the inverse formula put $r=|x|$, take an orthogonal $O$ sending $e_1$ to $x/r$ and substitute $p=Ou/r$. Then $p\cdot x=u_1$, $dp=r^{-3}du$, and $|p|^{-2}=r^2/|u|^2$. Multiplication by $r$ cancels both powers. This gives $T_xu=Ou/r$ away from zero and a Gaussian regularizer $\exp(-r^2|p|^2/(n+1))$. To prove these limits one must establish the distributional Fourier identity without any term at zero and pass to the approximate identity at continuity points. The shell estimates in the manuscript provide a proposed route. Merely agreeing away from the origin does not justify this step.

**Checked in Lean.** The forward limit transfers spatial dilation to $Q$ and forces a vanishing spatial member to have zero profile. The inverse limit gives the converse. Hence the nonzero spatial member gives a positive spectral value. [Spectral](StrictIsing/Spectral.lean) and [Continuum](StrictIsing/Continuum.lean) then give a member with $Q_f(p)=M>0$ for every $p\ne0$. At this member the inverse integral is independent of $x$ for every $n$. Uniqueness of limits gives $|x|f(x)=A$, with $A>0$ by nonnegativity and the forward limit. No explicit evaluation of the inverse Newton transform is required.

## 2. What the lattice reflection proof supplies

For three fixed sites $b=-\lfloor R\rfloor e_3$, $c=0$, $d=\lfloor R\rfloor e_3$, set $P=\sigma_b\sigma_c\sigma_d$. Let $H=\sum_a w_a\sigma_a$ be a signed probe supported across a separating plane from the three sites. Write $\theta$ for the reflection. The normalized deficit is
$$
 D(a)=\frac{G(a,b)G(c,d)+G(a,c)G(b,d)+G(a,d)G(b,c)-\langle \sigma_aP\rangle}{2h^2}.
$$

**Checked in Lean.** [Reflect](StrictIsing/Reflect.lean) splits an actual finite-volume Hamiltonian along the fixed sites, constructs the Gram form and passes through mirror-invariant exhaustions to the free state. The proof covers coordinate planes through lattice sites in either orientation and any mirror satisfying `Probe.Plane`. It does not cover the bond-plane translation operator used in the proposed derivative estimates. It gives
$$
 0\le \langle H\theta H\rangle,\qquad
 \left(\frac{\langle HP\rangle}{h^2}\right)^2
 \le \frac{\langle H\theta H\rangle}{h}
       \frac{\langle P\theta P\rangle}{h^3}.
$$
[Six](StrictIsing/Six.lean) proves that a moment on six distinct sites is at most $51m^3$ if each off-diagonal pair among those sites is at most $m$. It uses the library's four-spin Lebowitz inequality and its inductive inequality. The latter gives one direct term and at most sixteen subset terms, each bounded by $3m^3$. This is weaker than the known fifteen-pairing bound. The cubic power suffices.

On separated compact sets the Coulomb approximation and bounded total variation transfer the signed Newton cancellation
$$
 \sum_{a,a'}\frac{w_a w_{a'}}{|a-\theta a'|/R}\ \longrightarrow\ 0
$$
to $\langle H\theta H\rangle/h\to0$. The six reflected sites must be uniformly separated in rescaled units for each fixed test. Then $m=O(h)$. Repeating a fixed mark turns $P$ into a single spin. The same reflection inequality gives $\langle H\sigma_b\rangle/h\to0$ and its two counterparts. This removes three separate cancellation requirements. [Quadrature](StrictIsing/Quadrature.lean), [Linear](StrictIsing/Linear.lean), [Anchors](StrictIsing/Anchors.lean) and [PhysicalTest](StrictIsing/PhysicalTest.lean) prove that $\sum_a w_a D(a)\to0$.

For the aggregate of four probes put
$$
 L_R(a)=\max\{|a-b|,|a-d|\}/R.
$$
Using the farther mark in the pairing bound gives $D(a)\le 8A^2/L_R(a)$ on the negative support, whenever $1/2\le L_R(a)\le L$ for fixed $L$ and the marks are distinct. [Newton](StrictIsing/Newton.lean) proves this from the current input and Coulomb approximation. For a proposed lower bound $D\ge c_*>0$ on the core, let the aggregate positive weights have mass at least one there. If the negative weights have cost $\sum w_a^-/L_R(a)\le c_*/(32A^2)$, the entire negative contribution is at most $c_*/4$. The combined sum stays positive, contradicting its convergence to zero.

## 3. Paper construction of the open Newton lemma

**Scope.** This section verifies the intended geometric estimates on paper. The construction of the four probes, Riemann limits and integration by parts below remain outside the Lean proof.

Fix any $R_n>0$ with $R_n\to\infty$ and any $\tau>0$. The required cost is at most $\tau$. Write $R=R_n$, $x=a/R$, $\delta_R=\lfloor R\rfloor/R$ and $\rho^2=x_1^2+x_2^2$. Then
$$
 L_R(a)^2=|x|^2+\delta_R^2+2\delta_R |x_3|.
$$
Thus eventually $1/L_R(a)\le 2$ everywhere and $1/L_R(a)\le1/|x|$ off zero.

Take smooth cutoffs between zero and one. Let $\xi=1$ on the unit ball with support in the ball of radius two. Let $\zeta=0$ on $(-\infty,0]$ and $\zeta=1$ on $[1,\infty)$. For $T>3$ and $0<e<1/8$ define
$$
 \phi_T(x)=\frac{\xi(x/T)}{\sqrt{1+|x|^2}},\qquad
 \psi_e(x)=\zeta\!\left(\frac{\log(\rho/e^2)}{\log(1/e)}\right),\qquad
 w(x)=-\Delta(\phi_T\psi_e)(x).
$$
Extend $\psi_e$ by zero on the axis. The mesh weights are $\lambda R^{-3}w(a/R)$ with $\lambda=128$. On the core $\|a\|_\infty\le\lfloor R/4\rfloor$, $a_1\ge R/8$, both cutoffs equal one in a neighborhood. Here $w=3(1+|x|^2)^{-5/2}\ge3/2^{5/2}$. The core's rescaled volume converges to $1/32$, so its limiting lower mass is at least $128\cdot3/(32\cdot 2^{5/2})>1$.

The negative part of $-\Delta\phi_T$ is confined to $T\le|x|\le 2T$ and is bounded by $C/T^3$ there. Its weighted cost before multiplication by $\lambda$ has limsup at most $6\pi C/T$, by integrating $1/|x|$ over that annulus. On the fixed support of $\phi_T$,
$$
 \|\Delta(\phi_T(\psi_e-1))\|_1
 \le C_T\left(e^2+\frac{e}{\log(1/e)}+\frac1{\log(1/e)}\right).
$$
For the last two terms use the cylindrical area element $\rho\,d\rho$, $|\nabla\psi_e|\le C/(\rho\log(1/e))$ and $|\Delta\psi_e|\le C/(\rho^2\log^2(1/e))$ on $e^2<\rho<e$. The latter uses $\Delta\log\rho=0$ there. The cost of this correction has limsup bounded by twice that norm before scaling. First take $T$ large, then $e$ small enough to give a strict margin below $\tau$ after scaling. All subsequent Riemann sums involve fixed compactly supported continuous functions. The support avoids the three marked sites and $L_R\le2T+1$ on it.

Split $\phi_T\psi_e$ by a smooth partition of unity subordinate to the four open half-spaces $\pm x_1>0$, $\pm x_2>0$. The compact support is disjoint from their common excluded axis. Each component $\phi_i$ has compact support strictly within its own half-space. Use $w_{i,a}=-\lambda R^{-3}\Delta\phi_i(a/R)$, and choose a parallel integer site mirror between that support and the axis, rounding a fixed continuum separating plane times $R$ to the nearest integer. The rescaled mirrors converge uniformly on compact sets. This separates the six marked and mirrored sites from one another and the support from its mirror by positive rescaled distances. Empty components may use any separated parallel plane. All eventual conditions allow arbitrary choices for finitely many initial indices.

The total variation of the double weights is the square of a bounded single variation. The reflected double Newton sum tends to
$$
 \lambda^2\iint
 \frac{\Delta\phi_i(x)\Delta\phi_i(y)}{|x-\theta y|}\,dx\,dy=0.
$$
The equality follows by integrating twice in $x$ against a kernel harmonic near the support. Uniform separation makes the error from mirror rounding tend to zero. **Add the four signed Laplacians before taking positive and negative parts.** Derivatives of the partition cancel only in the sum. Use an enclosing finite box containing the core for the aggregate and the two parts of the aggregate for `pos` and `neg`. Linearity gives the required identity for every lattice function. This supplies the intended paper witnesses in the order $\tau,T,e,n$.

## 4. Independent finite check

[reflection.py](checks/reflection.py) enumerates all $4096$ configurations of a $3\times2\times2$ free box with 20 edges. The four triples of axis denominators for $\tanh K_i=1/d_i$ are $(2,2,2),(3,3,3),(3,4,5),(11,7,3)$. For every three-site subset of one outer face and every nonzero vector in $\{-2,-1,0,1,2\}^4$ on the opposite face, it compares both sides after clearing partition functions. All 9,984 triple and 29,952 repeated-mark inequalities passed. It also checks the six-site moment against $15m^3$ on each such choice of sites. The [exact output](checks/reflection.log) records the worst squared ratios. The finite control tests signs, indices and normalization independently of Lean. It does not establish a critical exponent.
