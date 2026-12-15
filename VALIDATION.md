# Validation of the proposed strict bound

**15 December 2026 · Initial internal research audit**

See [the fourth verification package](PROOF.md) for current Lean coverage. The open items below are historical. This page describes the original five-input reduction and its supporting calculations.

## Verdict

I found no counterexample or fatal mathematical error in the proposed argument after checking the steps below. There is a gap between that assessment and an unconditional Lean proof. The first Lean package gives a reduction to five inputs. The continuum construction and the reflection test require the most scrutiny. The draft has no independent external validation. See [the priority review](PRIOR_ART.md) before citing a possible contribution.

The model is exactly the zero-field nearest-neighbour Ising ferromagnet on $\mathbb Z^3$. A finite free cube has weight
$$
 \exp\left(K\sum_{\{x,y\}\subset Q_n,\ \|x-y\|_1=1}\sigma_x\sigma_y\right).
$$
The [upstream Hamiltonian](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Hamiltonian.lean) sums over an unordered edge finset. [Model.lean](StrictIsing/Model.lean) uses $J=1$, external field zero and $\beta=K$. Marks are reduced by symmetric difference. This preserves $G(x,x)=1$. Stage values before the marks enter the box can be zero. All limits are along actual induced cubes with free boundaries.

## What Lean proves

Read the [theorem types and axiom lists](checks/axioms.log) and [top-level deductions](StrictIsing.lean) together. The standard axiom lists do not discharge any propositions appearing to the left of the conclusion.

1. For $K>0$, finite free correlations converge to the infinite-volume correlations. At every positive coupling these are left continuous. A finite stage witnesses any strict lower inequality at the endpoint, and monotonicity controls the upper side. The same holds for every fixed-radius bubble. [Model](StrictIsing/Model.lean)
2. Define $K_\chi$ to be the supremum of nonnegative couplings with summable spin row. For each $0\le K<K_\chi$, all truncated bubbles are bounded by a finite constant depending on $K$. With the spatial comparison below, $B_R\le730(R/r)^3B_r$. Hence failure of the strict bound produces a subcritical sequence with the full envelope for each fixed positive real dilation. [Decay](StrictIsing/Decay.lean) and [Selection](StrictIsing/Selection.lean)
3. In a compact dilation family satisfying the stated continuity, nonzero and line-representation assumptions, one member has Fourier density $M/|p|^2$ away from zero with $M>0$. [Spectral](StrictIsing/Spectral.lean)
4. For three distinct fixed marks the negative half-cumulant $J$ is nonnegative in the free infinite-volume state. The fourth mark is unrestricted. The proof transfers the finite Lebowitz inequality and simplifies coincident marks algebraically. Translation invariance is also derived. [Lebowitz](StrictIsing/Lebowitz.lean) and [root module](StrictIsing.lean)
5. Given finite-current identities, weighted Cauchy–Schwarz, the two-visit estimate and a limit of moments give (3) of [Current](manuscript/Current.md). Fixed marks and a fixed observation set are held still during that volume limit. The site configuration may subsequently vary with the scale index. [Current](StrictIsing/Current.lean) and [CubicCurrent](StrictIsing/CubicCurrent.lean)
6. The uniform lower bound on $J/h^2$ follows on an explicit core from the same two-point convergence, scale envelope and current input. A four-patch test contradicts this lower bound given the reflection estimates. [Geometry](StrictIsing/Geometry.lean), [SameScale](StrictIsing/SameScale.lean), [Test](StrictIsing/Test.lean) and [Reduction](StrictIsing/Reduction.lean)
7. Given the relative estimate and the spatial comparison, the same positive exponent saving holds for the spin and the truncated susceptibility. In the formal theorem $r^{1+\eta}G_K(x)\le D$ whenever $\|x\|_\infty\ge r\ge1$ and $X_r\le D r^{2-\eta}$, where $\eta=\delta/2$ is a bound parameter. [Power](StrictIsing/Power.lean)

## Five inputs of the original reduction

| Input | Exact obligation and present status |
|---|---|
| `0 < Kχ` | Positive real susceptibility threshold. The physical result follows from standard high- and low-temperature theory. The development does not establish that fact or identify the threshold with the plus-state transition. |
| [`Comparison`](StrictIsing/Decay.lean) | For all relevant $K$, $r\ge1$, $\|x\|_\infty\ge r$ and $\|y\|_\infty\le\lfloor r/3\rfloor$, prove $G_K(x)\le G_K(y)$. This follows on paper from the axial comparisons since $\|y\|_1\le r$. The relative theorem needs $K<K_\chi$, and the power theorem includes equality. |
| [`CurrentInput`](StrictIsing/Geometry.lean) | For each $k>0$, distinct $a,b,c,d$ and disjoint finite $U$, all sufficiently large finite boxes must admit [`Data`](StrictIsing/Current.lean) for their actual two- and four-point functions. This includes the fixed-total sign inequality, parity and visits, normalized counting identities, two-group factorization and two-visit majorant. A proof for an arbitrary array satisfying these conditions is insufficient to construct the array. |
| [`CompactnessInput`](StrictIsing/Reduction.lean) | For every selected sequence satisfying `BubbleSequence`, construct a nonempty `Atlas`. In particular construct its compact parameter space and Fourier transforms, prove continuity on the frequency sphere, nontriviality, dilation and both sets of Stieltjes restrictions. Show that any positive Coulomb member has a realizing lattice sequence satisfying `BubbleScales` and `Coulomb`. This last assertion includes the Fourier inversion step. |
| [`ReflectionInput`](StrictIsing/Reduction.lean) | For **every** $A>0$ and sequence $K_n,R_n,h_n$ with the bubble envelope and local uniform Coulomb profile $A/|x|$, and for each $c>0$, construct [`TestData`](StrictIsing/Test.lean) for the normalized deficit on the prescribed core. It requires the four reflected patches, their estimates and the mesh and cutoff bounds below. The first package checks the consequence of these data. The second proves the reflection inequalities and reduces the test construction to geometry. |

The last two interfaces package substantial analysis. In particular, existence of suitable test data is a strong condition. Reading it as an established property of the physical model would assume away the hardest part of the task.

## Checks on the proposed argument

### Scales and Fourier representation

The maximizing radius in [Spin §1](manuscript/Spin.md) is taken over the whole integer tail. A maximum restricted to the original violating interval would lose control at dilations larger than one. The unit-box normalization and the half-box envelope leave a positive fraction of squared mass on a compact annulus. For an arbitrary realizing sequence only the upper envelope is retained. The change $(R,h)\mapsto(tR,h/t)$ multiplies $R^3h^2$ by $t$, and the numerator at $a$ becomes the old numerator at $ta$. The diagonal choice must preserve the envelope for countably many positive rational factors, followed by approximation from above.

For diagonal lattice reflection the layer coordinate changes by at most one along each bond, so no bond jumps over the fixed layer. Translation by $e_1+e_2$ shifts the positivity mirror to $x_1+x_2=-1$, another lattice layer. For an axis, the corresponding half-integer reflection uses the nonnegative crossing expansion. The contractions are justified first on the algebraic span by boundedness of each vector's iterates. For a null vector the first Cauchy–Schwarz inequality already kills the next iterate.

The fourth directional derivatives in §2 are distributional. On a shell it suffices to integrate by parts in **one** direction on each patch, since the three available directions form a basis. The shell estimates sum to $C|p|^{-2}$, integrable near zero in three dimensions. Domination against Schwartz tests on both sides is needed to rule out an extra distribution supported at zero. For $q\ne0$, $\int (|q|^2+w^2)^{-1}dw=\pi/|q|$ controls narrowing the time packets locally uniformly in $q$. Before finiteness of the Stieltjes measure is known, the mixture kernels obey $2\lambda/(\lambda^2+w^2)\le1/|w|$ off zero against the finite Laplace measure. Monotone convergence of $w^2F$ then bounds the new measure's mass. Lean starts its line argument with finite measures.

### An alternative proof of spectral rigidity

Let $a=|q|^2>0$, $u>v>0$ and $H_t(s)=(t+a)/(t+s)$. At a maximum suppose $\int H_u\,d\nu=M$, $\int H_v\,d\nu\le M$ and $\nu(\mathbb R)\le M$. Set $d=(u+a)/(v+a)>1$. Then
$$
 (H_v-1)-d(H_u-1)
   =\frac{(u-v)(a-s)^2}{(v+s)(v+a)(u+s)}.
$$
The integral of the left side is at most $(1-d)(M-\nu(\mathbb R))\le0$. The right side is nonnegative and vanishes only at $s=a$. Thus $\nu=M\delta_a$. This argument needs only one smaller frequency and avoids differentiation under the integral. The [Lean proof](StrictIsing/Spectral.lean) handles axial and diagonal parametrizations and propagates equality by coordinate changes and sign symmetry.

### Quantitative same-scale check

Put $m=\lfloor R\rfloor$, $b=-me_3$, $c_0=0$, $d=me_3$. Use the moving marks $a$ in $Q_{\lfloor R/4\rfloor}$ with $a_1\ge R/8$. This core has positive rescaled volume, avoids coincidences and lies in the Euclidean unit ball after scaling. The observation cube $U=4me_1+Q_m$ has at least $R^3$ sites for $R\ge2$. All four rows on $U$ have distances in $[R,12R]$. Therefore for sufficiently large indices
$$
 (A/24)h\le G(x,z)\le 2Ah,\qquad
 \sum_{z,y\in U}G(z,y)^2\le |U|B_{\lfloor2R\rfloor}\le3 |U|^2h^2.
$$
Here $A$ is the spatial Coulomb amplitude. The finite inequality gives
$$
 D_n(a)=J(a,b,c_0,d)/h^2 \ \ge\ c_*=\frac{(A/24)^8}{8(2A)^4\,3}>0.
$$
The factor of eight includes the two pairings and both two-visit factors. The scale envelope, observation geometry and pair estimates all refer to the same $n$. This is where a result at an unrelated sequence of selected critical radii would fail.

### Direct test without extracting a four-point limit

Here is a second derivation of the contradiction in [Spin §4](manuscript/Spin.md). It clarifies the content required of `ReflectionInput`. The first package proves the final finite-sum argument from the specified estimates. For the new weighted variant see the [second package](FRONTIER.md).

For a real compact smooth test $\phi$ write
$$
 L_n(\phi)=R^{-3}\sum_a D_n(a)(-\Delta\phi)(a/R).
$$
The Laplacian is taken in continuum space **before** sampling. Suppose first that the support lies in one of $x_1>0$, $x_1<0$, $x_2>0$, $x_2<0$. Separate the support from the third axis by a plane at a fixed positive distance from both. Let $\theta_n$ be its nearest lattice site reflection after scaling. Put $P=\sigma_b\sigma_{c_0}\sigma_d$ and $H=R^{-3}\sum_a(-\Delta\phi)(a/R)\sigma_a$. Apply reflection positivity on the side containing $H$ to $H$ and $\theta_n P$. It gives
$$
 |\langle HP\rangle/h^2|^2
 \le \frac{\langle H\theta_n H\rangle}{h}
      \frac{\langle P\theta_n P\rangle}{h^3}.
$$
The first factor tends to zero by uniform convergence on separated supports, Riemann sums and integration by parts against the harmonic Coulomb kernel. The second is bounded by the Wick upper bound with fifteen pairings. Each of the six sites is separated from every other by at least a constant times $R$ for this fixed test. The disconnected terms divided by $h^2$ vanish by the same integration by parts in one variable. Thus $L_n(\phi)\to0$. A smooth partition of unity gives this for tests supported off the third axis. The powers $h$ and $h^3$ in the two factors are essential.

The standard pairing bound (10) gives $0\le D_n\le C$ uniformly in $a$ for all large $n$. Indeed choose one of the two outer fixed marks at max-distance at least $\lfloor R\rfloor$ from $a$. The axial comparison bounds that factor by $O(h)$, while the other factor is at a fixed macroscopic separation. On each annulus $T\le|a/R|\le2T$ with fixed $T\ge3$, use the pairing through the central mark and Coulomb convergence to get $D_n\le C'/T$ eventually. The constant $C'$ is independent of $T$, while the first admissible index may depend on $T$.

Choose $V(x)=(1+|x|^2)^{-1/2}$ and a radial smooth cutoff $\xi$ equal to one on the unit ball and zero outside radius two. Set $\phi_T(x)=V(x)\xi(x/T)$. Direct differentiation gives
$$
 -\Delta V=3(1+|x|^2)^{-5/2}.
$$
Hence $-\Delta\phi_T$ is nonnegative inside radius $T$ and bounded below on the unit ball by $3/2^{5/2}$. The cutoff derivatives make $|\Delta\phi_T|\le C T^{-3}$ on the outer annulus. Split $-\Delta\phi_T$ into its positive and negative parts. The sampled positive part, including $R^{-3}$, has mass at least some fixed $a_0>0$ on the core above for all large $n$, by its positive limiting volume. The negative part contributes at most $C''/T$ after multiplying by $D_n$ and summing. No weak limit of $D_n$ is used.

For any proposed lower constant $c>0$ take $E=c a_0/4$ and then fix $T$ large enough to put the tail below $E$. Use the logarithmic cutoff $\psi_\epsilon$ of [Spin §4.3](manuscript/Spin.md), vanishing when $\rho=\sqrt{x_1^2+x_2^2}\le\epsilon^2$ and equal to one for $\rho\ge\epsilon$. On the fixed support of $\phi_T$,
$$
 \|\Delta(\phi_T\psi_\epsilon-\phi_T)\|_1
 \le C_T\big(\epsilon^2+\epsilon/|\log\epsilon|+1/|\log\epsilon|\big).
$$
The last term follows from $\Delta\log\rho=0$ off the axis and integrating $\rho^{-2}/\log^2(1/\epsilon)$ with radial area element $\rho\,d\rho$. Fix $\epsilon$ sufficiently small. Since the absolute sampled error is bounded by a constant times a Riemann sum for this fixed integrable continuous function, eventually $|L_n(\phi_T\psi_\epsilon)-L_n(\phi_T)|\le E$. Use four patches for $\phi_T\psi_\epsilon$. Thus $L_n(\phi_T\psi_\epsilon)\to0$, whereas a uniform lower bound $D_n\ge c$ on the core would give $L_n(\phi_T\psi_\epsilon)\ge c a_0-2E>0$. Apply this with $c=c_*$. The order of choices is $c$, then $T$, then $\epsilon$, then a sufficiently large index. Uniform convergence on an expanding region is unnecessary.

## Independent finite controls

[diagram.py](checks/diagram.py) uses the constant term of $\prod_{ij}(k_{ij}+\sigma_i\sigma_j)$ where $\tanh K_{ij}=1/k_{ij}$. A mark toggles a parity mask. Clearing denominators gives an integer test of the observation bound and all three choices of two-pairing majorant. The exact [log](checks/diagram.log) records all 32,768 simple labelled graphs on six vertices at $\tanh K=1/3$, all three nonempty observation subsets, and 1,500 additional samples on seven through nine vertices with heterogeneous weights. In all, 101,304 cases passed, 85,890 with positive star sum. The three pairing choices gave 303,912 tests. These check moment inequalities, without certifying the existence of the counting data.

The three original scripts also reproduced their archived outputs byte for byte. They cover Walsh signs and selected fixed totals, switching and determinant examples, and a finite cubic calculation. The last two controls pertain to other applications in the archived manuscript. None of these computations determines a critical exponent, a numerical value of $K_c$, or divergence of the critical specific heat.
