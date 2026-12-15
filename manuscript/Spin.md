# A proposed strict power improvement for the cubic Ising model

**15 December 2026 · Research manuscript for independent review**

Let $\sigma_x\in\{-1,1\}$, $x\in\mathbb Z^3$. Use zero field and Gibbs exponent $K\sum_{\{x,y\}:x\sim y}\sigma_x\sigma_y$, one term per unordered nearest-neighbour bond. For $0\le K\le K_c$ use the infinite-volume free state. Write
$$
 G_K(x)=\langle \sigma_0\sigma_x\rangle_K,\qquad
 X_R(K)=\sum_{\|x\|_\infty\le R}G_K(x),\qquad
 B_R(K)=\sum_{\|x\|_\infty\le R}G_K(x)^2 .
$$
Subscripts $K$ are suppressed when clear. The continuum norm $|x|$ is Euclidean.

**Proposed theorem.** There exist $\delta\in(0,1)$ and $C<\infty$ such that uniformly for all $0\le K\le K_c$ and all integers $1\le r\le R$,
$$
 \boxed{\quad B_R(K)\le C(R/r)^{1-\delta} B_r(K).\quad}               \tag{1}
$$
In particular
$$
 G_{K_c}(x)\le C'(1+|x|)^{-1-\delta/2},\qquad
 X_R(K_c)\le C'R^{2-\delta/2}.                                      \tag{2}
$$
Thus the lower limit of $-\log G_{K_c}(x)/\log |x|$ at infinity exceeds one. If the spin exponent $\eta$ exists in the convention $G=|x|^{-(1+\eta)+o(1)}$, the implication is $\eta\ge\delta/2>0$. No value of $\delta$ is extracted. Neither a power-law asymptotic nor uniqueness of a scaling limit is assumed.

## Proof strategy and provenance

Failure of (1) produces a family of normalized continuum two-point functions with a uniform $1/|x|$ envelope and a local square-integral bound. Maximize $|p|^2$ times the Fourier density over this family. Equality at one frequency propagates along the coordinate and diagonal directions by reflection positivity, forcing a Coulomb kernel. For that kernel a Laplacian inserted into a correlation across a separating plane has zero reflected norm. Put three spins on a line. Their fourth cumulant as a function of one moving spin then extends to a bounded harmonic function on all of $\mathbb R^3$, hence vanishes. A four-current inequality forces it to stay strictly nonzero on the very same scales.

The proof uses spin comparisons as in [Aizenman and Duminil-Copin, Propositions 5.1 and 5.3](https://arxiv.org/pdf/1912.07973#page=24). The use of both types of lattice mirror, Fourier shells and Stieltjes restrictions closely follows [Z. Qiu, §§2–4](https://arxiv.org/pdf/2611.35889#page=8). The needed arguments are given below, with a spectral maximum in place of the general angular theorem. The four-colour inequality is due to [T. C. Huang, Hexagon 2612.01421v1, §§3–5](https://hexagonmath.org/pdf/2612.01421#page=5), reproduced in a weaker form with proof in [Current](Current.md). Both recent works are preprints. The argument here uses neither a conjectured rotation symmetry of higher moments nor an assertion of non-Gaussianity along unspecified subsequences.

## 1. Choosing the scales

The classical spin comparisons give, for $g(n)=G(ne_1)$,
$$
 g(\|x\|_1)\le G(x)\le g(\|x\|_\infty),\qquad
 g(s)\lesssim X_s/s^3,\qquad g(s)^2\lesssim B_s/s^3 .
$$
The last two inequalities follow by summing on the one-norm ball of radius $s$. These bounds and Cauchy–Schwarz give (2) from (1) with $r=1$. For $s\ge r\ge1$ a crude growth bound follows from monotonicity of $g$,
$$
 B_s\le B_r+C s^3g(r)^2\le C'(s/r)^3 B_r .                         \tag{3}
$$

Suppose (1) fails. Take $\epsilon_j=1/j$, $j\ge2$. Choose $K_j$ and integers $r_j\le N_j$ with
$$
 B_{N_j}/N_j^{1-\epsilon_j}>j B_{r_j}/r_j^{1-\epsilon_j}.
$$
We can take $K_j<K_c$. Each strict finite-scale violation at $K_c$ persists from below. Indeed by GKS, each free correlation is the supremum of its finite-volume values. Taking the supremum over $K<K_c$ commutes with the volume supremum, and each finite-volume value is continuous. By [subcritical exponential decay](https://arxiv.org/abs/1502.03050), the full bubble at each such $K_j$ is finite.

Maximize $B_s/s^{1-\epsilon_j}$ over **all** integers $s\ge r_j$ at $R_j$. The objective tends to zero at infinity. By (3), $j<C'(R_j/r_j)^{2+\epsilon_j}$, hence $R_j/r_j\to\infty$. Put $h_j=(B_{R_j}/R_j^3)^{1/2}$. Then
$$
 \limsup_j\frac{B_{\lfloor aR_j\rfloor}(K_j)}{R_j^3 h_j^2}\le a
 \qquad\text{for every fixed }a>0 .                                 \tag{4}
$$
Indeed eventually $s=\lfloor aR_j\rfloor\ge r_j$ and the ratio is bounded by $(s/R_j)^{1-\epsilon_j}$.

## 2. A compact family

Let $\mathcal F$ consist of all continuous functions on punctured space obtained as locally uniform limits off zero of
$$
 f_j(x/R_j)=G_{K_j}(x)/h_j,\qquad x\in\mathbb Z^3 ,
$$
for **any** sequence with $0\le K_j<K_c$, $R_j\to\infty$, $h_j>0$ and (4). Local uniformity refers to the supremum of the error on lattice points of compact subsets of punctured space. We allow real $R_j$ and only take integer parts in box sizes. The normalization $h_j$ is free in the definition. This is important for dilations.

### 2.1 Regularity from the lattice mirrors

Let $v$ be a signed coordinate vector or a sum of two signed coordinate vectors on different axes. Reflection $\theta$ in $v\cdot x=0$ gives a positive semidefinite form on variables in the closed positive half-space, $(A,B)=\langle\overline{\theta A}B\rangle$. Indeed the two open halves are independent reflected copies given the fixed sites in a symmetric finite free box or symmetric exhaustion. No nearest-neighbour edge skips the plane. Pass to the free limit. For a coordinate half-integer mirror the crossing weights expand into products of a monomial and its reflection with nonnegative coefficients. These arguments also apply to translated mirrors of the same kinds.

On the span of spin symbols $[x]$ in the closed half-space, use the reflected form $([x],[y])=G(x-\theta y)$. Translation $T[x]=[x+v]$ is symmetric. For any finite vector $A$ the norms $\|T^m A\|$ are bounded by the sum of absolute coefficients. The inequality $\|TA\|^2\le\|A\|\|T^2 A\|$ and iteration make $T$ a contraction on the quotient and completion. It is positive because $([x],T[y])$ is the form for the mirror $v\cdot x=-|v|^2/2$, a site mirror for diagonals and a half-integer mirror for axes. Hence its spectrum lies in $[0,1]$.

Write $x=y+kv$ with $k=\lfloor x\cdot v/|v|^2\rfloor\ge6$. For $m=1,\ldots,4$ let $\Delta_v$ denote forward difference by $v$. Then
$$
 |\Delta_v^m G(x)|\le C_m k^{-m}g(\lfloor k/3\rfloor).               \tag{5}
$$
Indeed $G(x)=([y],T^k[0])$. Put $a=\lfloor k/3\rfloor$, move $T^a$ to both outside vectors, and use $\sup_{0\le t\le1}t^{k-2a}(1-t)^m\le C_m k^{-m}$. The squared norms of the two vectors are $G(y-\theta y+2av)$ and $G(2av)$, both at most $g(a)$.

On an annulus $L\le |x/R_j|\le 4L$ choose the largest signed coordinate as $e_1$ and the other signs so all coordinates are nonnegative in this frame. The directions $e_1,e_1+e_2,e_1+e_3$ have scalar products with $x$ at least $|x|/\sqrt3$. This lower bound with a smaller constant persists on a conical neighbourhood. These three directions form an integer basis. By (4) and $g(s)^2\lesssim B_s/s^3$, on each such fixed neighbourhood the normalized functions are bounded by $C/L$ and their first differences by $C/(R_j L^2)$ for large $j$. Short displacements are sums of steps in the basis of total length at most a constant times the displacement, so these estimates give local equicontinuity. By interpolation and diagonal compactness we have a locally uniform limit along a subsequence. It satisfies
$$
 0\le f(x)\le C/|x|,\qquad
 \|\partial_v^m f\|_\infty\le C_m L^{-1-m}                           \tag{6}
$$
on the smaller conical pieces of that annulus for each of the three indicated $v$. For the derivative assertion apply (5) after multiplying differences by $R_j^m/h_j$ and sum by parts against smooth tests. This gives bounded distributional derivatives with the stated constants. A finite conical cover works at every $L$.

### 2.2 Closure, mass and positivity

For every fixed $a>0$, the mass $R_j^{-3}\sum_{\|x\|_\infty\le aR_j} f_j(x/R_j)$ has upper limit at most $C a^2$ by (4) and Cauchy–Schwarz. This prevents an atom at zero. The analogous squared mass has upper limit at most $a$. In particular the sequence of §1 has a **nonzero** limit along a subsequence. Its squared mass in the unit cube is one and at most half can disappear into a cube of radius $1/2$, by (4). On the intervening annulus use uniform convergence and Riemann sums.

The family is sequentially compact. Given $f^{(n)}\in\mathcal F$, use (6) to extract a locally uniform limit on punctured space. For its realization by lattice functions, enumerate the positive rationals. From the sequence realizing the $n$th member choose one term with scale at least $n$, error at most $1/n$ on $1/n\le |x|\le n$, and ratios in (4) at most $a+1/n$ for the first $n$ rationals. Monotonicity of the box sum extends the limiting inequalities to all real $a>0$ from above. The family is closed under $f(x)\mapsto t f(tx)$ for every fixed $t>0$. Replace $R_j,h_j$ by $tR_j,h_j/t$. In (4) the denominator is multiplied by $t$, and $a$ on the old scale becomes $ta$.

Each $f$ is even, cubically symmetric, positive definite as a distribution, and reflection positive for the coordinate and diagonal mirrors. Indeed approximate compact smooth tests by lattice sums with weights $R_j^{-3}$, keep the half-space tests strictly inside, and pass in the two-point quadratic forms. Away from the diagonal or reflected diagonal use uniform convergence. At separation at most $a$, the bound $Ca^2$ just proved controls the error. This also proves convergence for two arbitrary, possibly different, smooth compact tests. All claims so far concern only two-point functions.

## 3. A maximum in momentum space

Write $F=\widehat f$ with transform $\widehat f(p)=\int e^{-ip\cdot x} f(x)\,dx$ in the tempered sense.

### 3.1 Fourier bounds

For $f\in\mathcal F$ the transform is an ordinary continuous function off zero, with
$$
 0\le F(p)\le C |p|^{-2}.                                          \tag{7}
$$
There is no distribution supported at zero to add. To see this, partition punctured space smoothly on dyadic shells $L\le |x|\le4L$ and the finitely many cones in §2. Use scaled copies of fixed cutoffs. The shell transform is bounded by
$$
 C L^2 \min\{1,(L|p|)^{-4}\}.
$$
The first bound is by integration. For each piece choose a basis direction with $|v\cdot p|\ge c|p|$ and integrate by parts four times, using the product rule and (6). The $L^1$ norm of this derivative is $O(L^{-2})$. The bounds sum locally uniformly off zero to at most $C|p|^{-2}$. This majorant is locally integrable in three dimensions and integrable against Schwartz tests at infinity. On the spatial side $C/|x|$ gives the corresponding domination. The series therefore represents the entire distributional transform. Positivity follows by testing the quadratic form, since a negative open patch would admit a smooth Fourier test supported there. Compact spatial tests extend to Schwartz tests by approximation. The same shell bounds show that locally uniform convergence of $f$ off zero gives locally uniform convergence of $F$ off zero, by keeping finitely many shells first.

It follows that
$$
 M=\sup_{f\in\mathcal F,\ p\ne0}|p|^2 F(p)
$$
is positive and finite. Positivity uses the nonzero member of §2. Under $f(x)\mapsto t f(tx)$ the density becomes $t^{-2}F(p/t)$. Thus we may restrict to $|p|=1$ by choosing $t=1/|p_{\rm old}|$. By compactness the supremum is attained. Fix this maximizing $f,F$ and a maximizing frequency $p_*$.

### 3.2 Restrictions to lines

Let $n$ be a unit normal in any of the axial or diagonal directions used in §2. For $0\ne q\perp n$ we claim
$$
 F(q+wn)=\int_{(0,\infty)}\frac{d\nu_q(s)}{w^2+s}\quad(w\ne0),
 \qquad \nu_q((0,\infty))\le M .                                    \tag{8}
$$
Here no uniformity of the measures in $q$ is required.

Indeed
$$
 H_q(t)=\frac{1}{2\pi}\int_{\mathbb R} e^{itw} F(q+wn)\,dw
$$
is real, even, continuous, bounded and tends to zero at infinity. Use mirror symmetry, (7) and the Riemann–Lebesgue lemma. For positive $t_i$, the matrices $[H_q(t_i+t_j)]$ are positive semidefinite. To verify this take a sum of narrow smooth time packets around the $t_i$, with arbitrary coefficients and the same transverse Schwartz test. Reflection positivity and Fourier inversion give the positive quadratic form averaged with the squared modulus of its transverse transform, up to a positive constant. The packets may tend to point masses since (7) is integrable in $w$ locally uniformly for $q\ne0$. Take transverse Fourier tests supported in shrinking balls about $q$ with unit squared integral. Continuity in $q\ne0$ gives the assertion at the specified $q$. Spatial Schwartz tails are allowed by the same approximation as in §3.1. Continuity extends the assertion to zero times.

For completeness, any bounded continuous $H$ with this matrix positivity on nonnegative times has a positive Laplace representation. For dyadic step $h=2^{-j}$ set $\ell(X^k)=H(kh)$ on polynomials. Matrix positivity, also at half-shifted times, gives $\ell(P^2),\ell(XP^2)\ge0$. Multiplication by $X$ is symmetric in this form. For fixed $P$ its iterates have bounded norms by boundedness of $H$, so the contraction argument of §2.1 applies. The spectral measure at $1$ (the constant polynomial) is a positive measure $\mu_h$ on $[0,1]$ giving these moments. By polynomial density its image under $x\mapsto x^{2^j}$ is $\mu_1$. Thus $H(t)=\int x^t\,d\mu_1(x)$ for positive dyadic times, hence all $t>0$. Continuity at zero rules out an atom at zero. For $H_q$ the decay at infinity rules out an atom at one as well.

Changing variables to $\lambda=-\log x$ gives $H_q(t)=\int e^{-\lambda|t|}\,d\rho_q(\lambda)$ with finite positive measure on $(0,\infty)$. Transforming back gives (8) with $\nu_q$ the image of $2\lambda\,d\rho_q(\lambda)$ under $\lambda\mapsto\lambda^2$. The transform of each exponential is $2\lambda/(\lambda^2+w^2)$ of integral $2\pi$, so the mixture is valid in $L^1$, then pointwise by continuity off $w=0$. Monotone convergence after multiplying by $w^2$ and taking $w\to\infty$ gives the mass bound from the definition of $M$.

### 3.3 Propagating equality

If $|p|^2F(p)=M$ and $p=q+w_0 n$ with $q\ne0$, $w_0\ne0$, then **every point of that line attains equality**. Put $u=w_0^2$, $a=|q|^2$. As a function of $z=w^2>0$, the integral in (8) is bounded above by $M/(z+a)$ with equality at $u$. Its first derivative must also agree there. Differentiation under the finite measure is legitimate because $u>0$. Consequently
$$
 \int \left(\frac{u+a}{u+s}-1\right)^2\,d\nu_q(s)
 =\nu_q((0,\infty))-M\le0 .
$$
Thus the mass is $M$ and all of it lies at $a$. Equation (8) and continuity at $w=0$ give the assertion.

Starting at $p_*$, set nonzero coordinates to zero one at a time by this rule until only one remains. Use symmetry to write that point as $(a,0,0)$ with $a>0$. The line in direction $e_1+e_2$ contains $(2a,a,0)$. Next the $e_1$ direction gives all $(x,a,0)$ and the $e_2$ direction gives all $(x,y,0)$ for $x\ne0$. For any $x\ne z$, use the line from $(x-z,y,0)$ in direction $e_1+e_3$ to obtain $(x,y,z)$. Each application has both required projections nonzero at its starting point. Continuity covers all remaining nonzero frequencies. We have proved
$$
 F(p)=M/|p|^2,\qquad f(x)=\frac{M}{4\pi |x|}\quad(x\ne0).           \tag{9}
$$
The last equality uses the ordinary three-dimensional fundamental solution of $-\Delta$ with our Fourier convention. Equivalently transform $e^{-m|x|}/(4\pi |x|)$ and let $m\downarrow0$. This proof forces just one member of the family to be Coulombic.

## 4. Three collinear spins exclude the maximizing member

Use a realizing sequence $R=R_j,h=h_j,K=K_j$ for (9). In particular (4) still holds. Take the sites
$$
 b=-\lfloor R\rfloor e_3,\qquad c=0,\qquad d=\lfloor R\rfloor e_3 .
$$
Write $J(a,b,c,d)$ for minus half the fourth cumulant as in [Current, §1](Current.md). By two-current switching and GKS,
$$
 0\le J(a,b,c,d)\le
 \min\{G(a-b)G(c-d),G(a-c)G(b-d),G(a-d)G(b-c)\}.                    \tag{10}
$$
Indeed $J$ is the connected weight common to the three pairings. This includes coincident marks, where for example $J(b,b,c,d)=G(b-c)G(b-d)$.

### 4.1 The same scales force a positive fourth cumulant deficit

For all $a$ with $\|a\|_\infty\le 2R$, choose observation sites $U$ in the cube of radius $R$ centred at $\lceil 6R\rceil e_1$. Uniform convergence to (9) away from zero puts all four rows to $U$ between $c_0 h$ and $C_0 h$ for fixed positive constants. By (4),
$$
 \sum_{z,w\in U}G(z-w)^2\le |U| B_{\lfloor 2R\rfloor}
 \le C |U| R^3 h^2 .
$$
Use [Current, inequality (3)](Current.md), whose right side involves this sum only once. Since $|U|\asymp R^3$, we get
$$
 J(a,b,c,d)\ge c_1 h^2\qquad(\|a\|_\infty\le 2R) .                  \tag{11}
$$
For coincident marks use the formula following (10). This step uses the finite-graph part of the four-colour argument alone. A non-Gaussian limit on some other sequence would be insufficient.

Consider the positive measures
$$
 \mathcal J_j=R^{-3}\sum_{a\in\mathbb Z^3}
             h^{-2}J(a,b,c,d)\,\delta_{a/R}.
$$
Their point masses are bounded by $C R^{-3}$. Indeed choose among $b,d$ a point at distance at least $\lfloor R\rfloor$ from $a$ in maximum norm. The corresponding factor in (10) is at most $g(\lfloor R\rfloor)=O(h)$ by monotonicity and (9), as is the other factor. Testing against $0\le\varphi\in C_c$ bounds the integral by $C R^{-3}\sum_a\varphi(a/R)\to C\int\varphi$. Thus on a subsequence $\mathcal J_j$ converges vaguely to $u(x)\,dx$ with bounded $u$. By (11), $u\ge c_1$ almost everywhere inside the cube of radius two. On the other hand $u(x)\le C/|x|$ almost everywhere for $|x|\ge3$, by (10) with the factor $G(a-c)$ and local convergence on every fixed annulus.

### 4.2 The reflected Laplacian vanishes

Let $\phi$ be a real compact smooth test in $x_1>0$. Choose a plane $x_1=t$ strictly between its support and $x_1=0$. Reflect on the lattice at $x_1=\lfloor Rt\rfloor$ by $\theta_j$, with continuum reflection $\theta$. Set
$$
 A_j=R^{-3}\sum_a(\Delta\phi)(a/R)\sigma_a,\qquad P_j=\sigma_b\sigma_c\sigma_d .
$$
Here $\Delta$ is the continuum Laplacian applied before sampling. The reflected form gives
$$
 |\langle A_j P_j\rangle|^2
 \le\langle A_j\theta_j A_j\rangle
       \langle P_j\theta_j P_j\rangle.
$$
After division by $h$ the first factor tends to
$$
 \iint\Delta\phi(x)\Delta\phi(y) f(x-\theta y)\,dx\,dy=0 .
$$
The two supports stay separated. Use (9), integrate by parts in $x$, and use harmonicity away from zero. The second factor is $O(h^3)$ since all six sites are mutually separated at scale $R$. In detail, the six-spin expectation is bounded by the sum of its fifteen Wick products. For distinct sites, in a current with these sources together with an empty-source current, the component of the first mark contains another mark. Union bound over these choices, switch the pair and iterate. Each factor is $O(h)$ by (9).

We obtain $\langle A_jP_j\rangle=o(h^2)$. Each disconnected pairing in the same average is also $o(h^2)$ because $h^{-1}\langle A_j\sigma_b\rangle$ tends to $\int\Delta\phi(x)f(x+e_3)\,dx=0$, and likewise at $c,d$. Hence $\int u\Delta\phi=0$. The same proof in $x_1<0$ and $x_2\gtrless0$ shows that $u$ is distributionally harmonic off the entire third coordinate axis. No limit of general six-spin functions is required.

### 4.3 Removing the axis

Write $\rho=(x_1^2+x_2^2)^{1/2}$ and let $\zeta$ be a smooth cutoff, zero up to zero and one from one onwards. For $0<\epsilon<1/2$ use
$$
 \psi_\epsilon(x)=
 \zeta\left(\frac{\log(\rho/\epsilon^2)}{\log(1/\epsilon)}\right)
$$
extended by zero at the axis. In each fixed compact cylinder the $L^1$ norms of its gradient and Laplacian are $O(\epsilon/\log(1/\epsilon))$ and $O(1/\log(1/\epsilon))$. Indeed $\Delta\log\rho=0$ off the axis and the second derivative term is bounded by $C/(\rho^2\log^2(1/\epsilon))$ on $\epsilon^2<\rho<\epsilon$. For arbitrary smooth compact $\phi$ test against $\phi\psi_\epsilon$ and pass to the limit using boundedness of $u$. We conclude $\Delta u=0$ on all of $\mathbb R^3$. Weyl's lemma and Liouville's theorem make $u$ constant, and decay makes it zero, contradicting (11).

This contradiction proves (1) and (2) subject to the arguments above. The proof does not identify a numerical critical temperature, prove the existence of $\eta$, or settle the divergence of the unweighted energy fluctuations. The [energy application](Energy.md) records the gain for that question. [Coupling](Coupling.md) applies (1) to an algebraic sequence converging to the critical activity.
