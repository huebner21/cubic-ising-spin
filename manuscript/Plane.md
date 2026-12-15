# A free-plane test without a boundary mixing hypothesis

**15 December 2026 · Application to an algebraic locator**

Let $\delta\in(0,1)$ satisfy [Spin, (1)](Spin.md), and put $\kappa=\delta^2/128$. On the free cube $\Lambda_L=[-L,L]^3\cap\mathbb Z^3$ let $P_{L,K}$ be the marginal law of just the spins on the central plane $x_1=0$. Define their Hellinger affinity
$$
 F_L(K,h)=\sum_\eta \sqrt{P_{L,K-h}(\eta)P_{L,K+h}(\eta)},\qquad 0<h\le K .
$$
For $0<h\le 1/L$ and large $L$, the proposed spin and energy estimates imply
$$
 \boxed{ \min_{K\in\{K_c-h,K_c\}}(-\log F_L(K,h))\gtrsim L^{2+\kappa} h^2 . }              \tag{1}
$$
For the first midpoint the two actual couplings are $K_c-2h$ and $K_c$. For the second they are $K_c-h$ and $K_c+h$. In both cases the proof only needs comparison estimates at or below criticality.

For example, at $h=L^{-1-\kappa/4}$ the total variation distance of the plane laws tends to one, while at each fixed subcritical midpoint and the same $h$ it tends to zero. This uses $1-F\le\mathrm{TV}\le\sqrt{1-F^2}$ and §3 below. No numerical value of $\kappa$ is needed for the polynomial in §4.

## 1. Mixed derivatives in an inhomogeneous cube

Let $H_+$ be the sum of bond products with an endpoint in the open positive half, plus half the products of bonds lying in the central plane. Reflect it to $H_-$. The total counts every physical bond once. Define $Z(a,b)=\sum_\sigma\exp(aH_++bH_-)$. With central spins fixed the two half sums factor into weights $W_a(\eta)W_b(\eta)$, with identical weight functions by reflection. Thus $P_{L,a}(\eta)=W_a(\eta)^2/Z(a,a)$ and
$$
 F_L(K,h)=\frac{Z(K-h,K+h)}
 {\sqrt{Z(K-h,K-h)Z(K+h,K+h)}} .
$$
Integrating the mixed derivative of $\log Z$ gives
$$
 -2\log F_L(K,h)=\int_{K-h}^{K+h}\int_{K-h}^{K+h}
                 \operatorname{Cov}_{a,b}(H_+,H_-)\,da\,db .          \tag{2}
$$

## 2. Boundary and temperature errors

We claim that for $K_c-2h\le a,b\le K_c$, $h\le1/L$, any physical bond product $X_e$ or $X_e X_f$ supported in $\Lambda_{\lfloor 3L/4\rfloor}$ differs in expectation from its critical infinite free value by $O(L^{-\delta})$, uniformly in those bonds. Here $X_e=\sigma_u\sigma_v$ for $e=uv$.

Use the zero-field Lebowitz bound, a direct consequence of [the pairing count](Current.md),
$$
 0\le \operatorname{Cov}(X_{uv},X_{kl})
 \le G(u,k)G(v,l)+G(u,l)G(v,k).                                   \tag{3}
$$
Compare two systems at the common critical coupling inside the cube, first deleting all edges crossing its outer boundary in a larger free box. Interpolation and the two-spin bound give an error at most $C L^2(L^{-1-\delta/2})^2=O(L^{-\delta})$ for each inner bond expectation. There are $O(L^2)$ crossing bonds and both spin factors span order $L$. GKS permits the critical infinite upper bound throughout. Pass to the free limit in the larger box.

Next lower the internal couplings from $K_c$ to $a,b$ and their average on the plane. For each inner bond the error is $O(h B_{3L})=O(L^{-\delta})$, by the same two-spin derivative inequality, Cauchy–Schwarz in the sum over internal edges, and [Spin, (1)](Spin.md).

For distinct $e,f$ use the [Edwards–Sokal coupling](https://arxiv.org/pdf/1808.00439#page=6). Both comparisons admit ordered FK configurations by stochastic monotonicity of the free random-cluster law. Write $p_e=1-e^{-2K_e}$ and $\omega_e$ for the open indicator. Then
$$
 \mathbb E\omega_e=p_e(1+\langle X_e\rangle)/2,\qquad
 \mathbb E(\omega_e\omega_f)=p_ep_f\langle(1+X_e)(1+X_f)\rangle/4 .
$$
The first differences are $O(L^{-\delta})$ since $|p_e-p'_e|=O(h)$. In the ordered coupling the joint opening difference is at most the sum of the marginal differences. Since all inner $p_e$ are bounded away from zero, the second identity gives the same error for $X_e X_f$. For $e=f$ the product is one. This proves the claimed error for all the observables used here. The coupling follows from the usual conditional independent opening of satisfied bonds. Stochastic ordering follows also from the single-edge conditional probabilities $p_e$ or $p_e/(2-p_e)$ according as the endpoints are already connected or disconnected, and a common uniform update. Work in a larger finite box before taking any limit.

## 3. Counting pairs across the plane

Use the stars $Y_x$ and critical covariance $C(z)$ from [Energy](Energy.md). Take upper and lower star centres in $\Lambda_{\lfloor L/2\rfloor}$ with first coordinates at least $1$ and at most $-1$ respectively. Each bond of a half occurs in at most two such stars. By GKS the mixed covariance dominates one fourth of the sum of those star covariances. For every $|z|=\|z\|_\infty\le D\le L/8$ with $z_1\le-2$ there are at least $cL^2(|z_1|-1)$ choices for the upper centre $x$ with lower centre $x+z$, and at most $CL^2(|z_1|-1)$. Choose the first coordinate in $[1,|z_1|-1]$ and both others in $[-L/4,L/4]$ for the lower count.

Each star covariance differs from $C(z)$ by $O(L^{-\delta})$ by §2. Use cubic symmetry only for the infinite state. The sum of $(|z_1|-1) C(z)$ over the indicated displacements is one sixth of the sum of $\sum_i(|z_i|-1)_+ C(z)$ over the whole displacement cube. For $|z|\ge2$ that weight before division by six is at least $|z|/2$. Consequently
$$
 L^{-2}\operatorname{Cov}_{a,b}(H_+,H_-)
 \ge c V(D)-C_0-C_1 D^4 L^{-\delta} .
$$
Take $D=\lfloor L^{\delta/4}\rfloor$. The last error is bounded, whereas [Energy, (1)](Energy.md) makes the first term at least $c' L^{\delta^2/128}$. Integrate in (2) to get (1) for the lower midpoint. For the centered midpoint $K_c$, retain only the square $[K_c-h,K_c]^2$ in (2). The discarded integrand is nonnegative everywhere by GKS. The retained square has one fourth of the total area and the same uniform lower estimate applies on it.

Conversely if $K+h<K_c$, use (3) and GKS to bound the covariances by products of infinite correlations at $K+h$. The number of placements at fixed displacement $z$ of the lower endpoints is at most $C L^2(1+|z|)$, including the half-weight bonds. In each product the row arguments differ from $z$ by bounded shifts. Absorb the weight by the uniform $O(1/(1+|z|))$ bound on one row and sum the other. Thus
$$
 -\log F_L(K,h)\le C L^2 h^2 \chi(K+h).                             \tag{4}
$$
This suffices for the subcritical assertion in the introduction.

## 4. A single polynomial per cube

For $L\ge2$ set $q=1+1/L$, $h=\log q$, $X=e^K$ and $m=6L(2L+1)^2$. Write $Z_{\alpha\beta}(X)=Z(K+\alpha h,K+\beta h)$ for signs $\alpha,\beta=\pm1$. Then
$$
 X^m Z_{\alpha\beta}(X)
 =\sum_\sigma X^{m+H_++H_-} q^{\alpha H_++\beta H_-}
$$
is a rational polynomial. Both exponents are integers, with the exponent of $X$ between zero and $2m$. Let $X_L$ be the first real root on $[q,\infty)$ of
$$
 p_L(X)=X^{2m}(Z_{--}Z_{++}-L^2 Z_{-+}^2)
$$
with fallback $q$ if there is no such root or the polynomial vanishes identically. Its degree is at most $4m$. Then
$$
 X_L\longrightarrow e^{K_c},\qquad
 0\le K_c-(\log X_L+h)\lesssim
        (\log L)^{-(2+\delta)/(4-\delta)}\quad(L\text{ large}).         \tag{5}
$$
Indeed $p_L\ge0$ exactly when $F_L\le1/L$. At $X=e^{K_c-h}$ this holds strictly for large $L$ by (1). On every interval $q\le X\le e^{b_0}$ with fixed $0<b_0<K_c$ the polynomial is strictly negative eventually by (4). The intermediate value theorem and the first-root choice give convergence and $\log X_L+h<K_c$ eventually. At the root, (4) and [Coupling, (1)](Coupling.md) give the rate.

This rate guarantee is weaker than that for the exhaustive search in [Coupling](Coupling.md), with only a single polynomial to specify. No large-volume root was evaluated. Threshold $L$ replaces the very slowly growing threshold in the previous construction. The gain comes from using the critical point at the upper end of the integration square, so the argument needs no estimate for critical plus-boundary effects. The eventual inequality in (5) does not certify the side of any individual small-volume root.
