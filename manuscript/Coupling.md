# Locating the critical coupling faster in radius

**15 December 2026 · Consequences of the proposed spin theorem**

Let $\delta\in(0,1)$ satisfy [Spin, (1)](Spin.md). We show that the power of the search radius in a finite algebraic approximation to the isotropic coupling improves strictly past $2/3$. The constants here are existential. This gives no new numerical interval at a prescribed radius.

Use the same zero-field cubic Hamiltonian. For $K<K_c$ put $\tau=K_c-K$, $\chi=\sum_xG_K(x)$ and $B=\sum_xG_K(x)^2$. Count the origin once in both. Let $L(K)$ be the sharp length of [Duminil-Copin and Panis, Definition 1.1](https://arxiv.org/pdf/2404.05700#page=4), using $\|\cdot\|_\infty$. Then, as $\tau\downarrow0$,
$$
 \boxed{\quad \chi(K)\lesssim\tau^{-(4-\delta)/(2+\delta)},\qquad
 L(K)\lesssim\tau^{-(3-\delta)/(2+\delta)}.\quad}                      \tag{1}
$$
In particular, these upper powers are strictly less than $2$ and $3/2$, respectively. The second refers to the sharp length, which is defined through an exit test.

## 1. Susceptibility

Write $b=\delta/2$, $g(n)=G_K(ne_1)$. For any $R\ge1$ the inner bubble is $O(R^{1-2b})$. On the outside keep one factor of $G$ and use the pointwise estimate $O(R^{-1-b})$ on the other. Thus
$$
 B\lesssim R^{1-2b}+\chi R^{-1-b}
 \lesssim \chi^\alpha,\qquad
 R=\lceil\chi^{1/(2-b)}\rceil,\quad
 \alpha=\frac{1-2b}{2-b}<\frac12 .                                   \tag{2}
$$

For a convenient direct normalization use [Switching, (1)](Switching.md), an adaptation of the [Aizenman–Fernández argument](https://webspace.science.uu.nl/~ferna107/papers/_86_Aiz_Fern_highd.pdf#page=39). Fix $x=0$, take $v=u+e_1$ and sum over all $u,y$. The case $y=x$ can be included since the first product on the right then equals the left. The result is
$$
 \chi^2\le \chi B+(1+2K B)\chi'(K).                                  \tag{3}
$$
Indeed, the sum over $u$ of each product of two rows with a fixed shift is bounded by $B$. The direct mixed covariance uses only first-direction bonds and is at most $\chi'$. The last sum in the switching estimate uses both orientations of each bond, giving the factor two. Physical couplings have not been doubled.

For the derivative, exhaust by finite free boxes and sum the derivatives of the row sums. On a compact subcritical interval with upper endpoint $K_0$, every mixed term is nonnegative and dominated by
$$
 G_{K_0}(k)G_{K_0}(y-l)+G_{K_0}(l)G_{K_0}(y-k)
$$
for bond $kl$. The sum over $y$ and bonds is finite by [sharpness](https://arxiv.org/abs/1502.03050). Dominated convergence applied to finite derivative integrals yields local absolute continuity and the stated derivative sum almost everywhere, which suffices.

The susceptibility tends to infinity at the transition. Indeed, a finite limiting row sum would make some large free-box exit score strictly less than one by shell summability and GKS, and the score would persist above the critical point. Equations (2)–(3) yield $\chi'\gtrsim\chi^{2-\alpha}$ close to criticality. Integrate $-(\chi^{\alpha-1})'\gtrsim1$ up to $K_c$. This gives the first assertion of (1).

## 2. Sharp length

For each finite $S\ni0$ write
$$
 E_S(K)=\sum_{\substack{x\in S,\ y\notin S\\x\sim y}}
       \langle\sigma_0\sigma_x\rangle^{\rm free}_{S,K} .
$$
The sharp length is the infimum of $k\ge1$ admitting such a set of diameter at most $2k$ and $K E_S(K)<1/2$. This uses the free correlation in the induced domain. For large $n$ with $4n\le L(K)$, [Duminil-Copin and Panis, Theorem 1.3, (1.13)](https://arxiv.org/pdf/2404.05700#page=5) gives
$$
 1\lesssim g(n)\left(X_{4n}+n\sum_{j=0}^{4n}(j+2)g(j)\right).
$$
Use $g(n)\lesssim\chi/n^3$ from the one-norm ball. The one-norm shell of radius $j$ has $4j^2+2$ sites for $j\ge1$, so $\sum_{j\ge1} j^2 g(j)\lesssim\chi$. Splitting at $R$ from (2) gives
$$
 \sum_{j\ge0}(j+2)g(j)\lesssim R^{1-b}+\chi/R
 \lesssim\chi^{(1-b)/(2-b)} .
$$
Consequently $1\lesssim\chi^2/n^3+\chi^{(3-2b)/(2-b)}/n^2$. The first term requires $n\lesssim\chi^{2/3}$ if it accounts for at least half the lower bound. The second allows $n\lesssim\chi^{(3-2b)/(4-2b)}$, the larger power since $b<1/2$. Take $n=\lfloor L(K)/8\rfloor$ when sufficiently large and substitute (1)'s susceptibility estimate to obtain its sharp-length assertion. Bounded $L$ requires no argument.

## 3. An algebraic sequence from below

For each $R\ge1$ let $t_R\in(0,1)$ solve
$$
 \min_{0\in S\subseteq[-R,R]^3\cap\mathbb Z^3}
       t_R E_S(\operatorname{atanh} t_R)=1,\qquad k_R=\operatorname{atanh}t_R .
$$
Every finite score is strictly increasing for positive $t$ by GKS, positivity and the explicit prefactor. At zero each is zero. At $t\uparrow1$ each tends to at least six since the origin component has at least six exiting edges and its correlations tend to one. The list is finite. Thus the root exists uniquely, the roots are nondecreasing with $R$, and every $t_R$ is algebraic. In fact the free moments are ratios of integer polynomials in $t$, with positive denominator, by expanding $\prod_e(1+t\sigma_x\sigma_y)$. This uses the ordinary Simon–Lieb score.

For $t<t_R$ some score is strictly below one, hence $\operatorname{atanh}t<K_c$ by the [finite-set criterion](https://arxiv.org/pdf/1502.03050#page=9) and continuity. This gives $k_R\le K_c$. For any fixed $K<K_c$, eventually the sharp-length set fits in the box since it contains zero, and its score with $\tanh K$ is below $1/2$. Thus $k_R\to K_c$. When $k_R<K_c$, we must have $R\le 2L(k_R)+2$, since otherwise a sharp-length witness again contradicts the defining minimum. Hence
$$
 \boxed{\quad 0\le K_c-k_R\lesssim R^{-(2+\delta)/(3-\delta)} .\quad}     \tag{4}
$$
The exponent exceeds $2/3$ by $5\delta/[3(3-\delta)]$. One can equivalently approximate $e^{2K_c}$ by the algebraic numbers $(1+t_R)/(1-t_R)$. This is an asymptotic guarantee in radius. Searching the full list and evaluating each partition sum is prohibitively expensive at large $R$. Formula (4) has no explicit error constant. It improves the asymptotic power underlying earlier project exit tests, while the earlier explicit bounds remain useful for finite guarantees. Nothing here determines the arithmetic type of the limit.

## 4. A single free cube with a strict lower root

For $\Lambda_R=[-R,R]^3\cap\mathbb Z^3$ define $\ell_R$ by the **single** equation
$$
 \tanh(\ell_R) E_{\Lambda_R}(\ell_R)=\tfrac12 .
$$
It has a unique positive root by §3. Every root is strictly subcritical by the exit criterion. If $s(\sigma)$ counts satisfied internal edges and $D_R(\sigma)=\sum_{x\sim y,\,x\in\Lambda_R,\,y\notin\Lambda_R}\sigma_0\sigma_x$, its activity $X=e^{2\ell_R}$ is the unique root above one of
$$
 2(X-1)\sum_\sigma D_R(\sigma) X^{s(\sigma)}
       -(X+1)\sum_\sigma X^{s(\sigma)}=0.                            \tag{5}
$$
This integer polynomial uses $6R(2R+1)^2$ physical edges. The exit count $6(2R+1)^2$ enters only the observable. Any fixed subcritical coupling eventually passes the half threshold by exponential decay. Hence $\ell_R\to K_c$, even without monotonicity.

At $\ell_R$ take $L=L(\ell_R)$. Use a set of diameter at most $2L+2$ with $\ell_R E_S(\ell_R)<1/2$. For a target at distance $R$, iterate the Simon–Lieb inequality with translated copies at each newly reached site. Each step moves at most $2L+3$ and multiplies the total weight by less than $1/2$. For the first $\lfloor R/(2L+3)\rfloor$ steps the target is outside the translated set before each step. Bound the last correlations by one. Thus by GKS and [the exit inequality](https://arxiv.org/pdf/1502.03050#page=19),
$$
 \tfrac12\le 6(2R+1)^2\,2^{-\lfloor R/(2L+3)\rfloor} .
$$
This implies $L\gtrsim R/\log R$ for large $R$. Inverting (1) now gives
$$
 \boxed{0<K_c-\ell_R\lesssim
             (\log R/R)^{(2+\delta)/(3-\delta)}=o(R^{-2/3}).}          \tag{6}
$$
The [radius-one check](cube_check.py) contracts the three layers exactly, counting all $2^{27}$ configurations. The degree-55 polynomial has its root above one in
$$
 (48413648482009/35184372088832,\ 24206824241005/17592186044416).
$$
This gives $\ell_1\approx0.1595898791$. It is a small control, well below useful numerical lower bounds.

## 5. A computable upper companion independent of the proposed power gain

Write $W_R$ for the free row sum in $\Lambda_R$ evaluated at $\ell_R$. For every $\ell_R\ge1/5$ one has
$$
 \ell_R<K_c\le \ell_R+4/\sqrt{W_R}.                                 \tag{7}
$$
For smaller $\ell_R$ simply use $K_c<1/2$ by comparison to a square layer. Eventually $\ell_R\ge1/5$ because $5\tanh(1/5)<1$ and the high-temperature path bound gives $K_c>1/5$. Indeed the number of simple paths of length $n\ge1$ from the origin is at most $6\cdot5^{n-1}$. Erasing a simple path from an odd-pair subgraph bounds its weight by $(\tanh K)^n$ times the even sum. The strict condition persists on a neighbourhood.

Here are constants for (7). For $1/5\le K<K_c$, the [classical infrared bound](https://math.caltech.edu/SimonPapers/65.pdf#page=3), in [this normalization](https://arxiv.org/pdf/2611.31872#page=21), gives
$$
 0\le \widehat G(p)\le\min\{\chi,1/[2K\sum_i(1-\cos p_i)]\}.
$$
For the infinite-volume version apply periodic Gaussian domination to finitely supported test functions and take the limit, using uniqueness below criticality. In the quadratic form for $(-\Delta)$ applied to a test this bounds the integral of $\lambda^2\widehat G$ by that of $\lambda/K$ against the squared test transform, where $\lambda=2\sum_i(1-\cos p_i)$. Trigonometric polynomial density and continuity give the pointwise bound off zero. By Parseval, $\lambda\ge4|p|^2/\pi^2$ on the Fourier cube and radial integration,
$$
 B\le\int_{\mathbb R^3}\min\{\chi,\pi^2/(4K|p|^2)\}^2\frac{dp}{(2\pi)^3}
    =\frac{\pi\sqrt\chi}{12K^{3/2}}\le3\sqrt\chi .
$$
For $\chi\ge100$, $B/\chi\le3/10$ and $1+2K B\le(1/10+\pi\sqrt5/6)\sqrt\chi<1.4\sqrt\chi$. Thus (3) gives $\chi'\ge\chi^{3/2}/2$. Integration gives $K_c-K\le4/\sqrt\chi$. When $\chi<100$ this also follows from $K_c<1/2$ and $K\ge1/5$. Use $W_R\le\chi(\ell_R)$ to obtain (7).

The width tends to zero since $\ell_R\to K_c$ and the row sum on every fixed smaller free cube converges to its critical value, with these critical sums unbounded as the smaller cube grows. Running maxima of lower endpoints and minima of upper endpoints give nested brackets. This explicit upper estimate is intentionally coarse. The faster power in (6) concerns the lower-root error, with no claim of that rate for the width in (7).
