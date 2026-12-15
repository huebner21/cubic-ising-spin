# A power improvement for critical energy fluctuations

**15 December 2026 · Application of the proposed spin theorem**

Use the critical free state of the cubic model of [Spin](Spin.md), with one physical bond per unordered pair. Put $X_e=\sigma_x\sigma_y$ for bond $e=xy$ and $Y_x=\sum_{y\sim x}X_{xy}$. In this note $|z|=\|z\|_\infty$. Write
$$
 C(z)=\operatorname{Cov}(Y_0,Y_z),\quad
 V(T)=1+\sum_{|z|\le T}(1+|z|) C(z),\quad
 \mathcal C=\sum_f\operatorname{Cov}(X_e,X_f).
$$
All summands are nonnegative by GKS. Cubic symmetry and double counting of the second bond give $\sum_z C(z)=12\mathcal C$.

**Proposed consequence.** For the same $0<\delta<1$ as in [Spin, (1)](Spin.md),
$$
 \boxed{\quad \sum_z (1+|z|)^{1-\delta} C(z)=\infty,\qquad
             V(T)\gtrsim T^{\delta/32} \quad(T\text{ large}).\quad}     \tag{1}
$$
This strengthens the earlier first-moment result. The first claim would hold for any critical spin estimate $g(r)\lesssim r^{-1-\delta/2}$ with $0<\delta<1$. The argument stops short of the unweighted sum.

## 1. One inequality on a plane

Set $G(x)=\langle\sigma_0\sigma_x\rangle$, $g(r)=G(re_1)$, $A_r=r^3g(r)^2$, $B_r=\sum_{|x|\le r}G(x)^2$. From [Spin](Spin.md), the classical comparisons and shell counting,
$$
 B_r\lesssim r^{1-\delta},\qquad B_{2r}-B_r\lesssim A_r\lesssim B_r,
 \qquad B_{ar}\lesssim_a B_r \quad(a\ge1\text{ fixed}).              \tag{2}
$$
We will need $1\lesssim A_rB_r$ for large dyadic $r$ and $B_r\to\infty$. Indeed [Duminil-Copin and Panis, Theorem 1.3](https://arxiv.org/pdf/2404.05700#page=5) gives
$$
 1\lesssim g(r)\left(\sum_{|x|\le4r}G(x)+r\sum_{j=0}^{4r}(j+2)g(j)\right)
 \lesssim g(r) r^{3/2}\sqrt{B_r}.
$$
For the second inequality use Cauchy–Schwarz and $\sum_{j\le4r}(j+1)^2g(j)^2\lesssim B_{4r}$ by one-norm shells. If $B$ were bounded, $A_r$ would be bounded below on all large dyadic scales, impossible since the disjoint shells $r/2<\|x\|_1\le r$ each contribute at least $cA_r$. In particular $g(r)\gtrsim r^{-2}$.

For $D$ dyadic write $E_D=\sum_{D/2\le |z|\le8D} C(z)$. We show that
$$
 A_r\lesssim B_r\sqrt{V(64r) B_r/r}
   +r^3\sum_{D\ge8r}D^{3/2}g(D/2)^3\sqrt{E_D}.                     \tag{3}
$$
The sum is dyadic. One can instead truncate it at any dyadic $P\ge8r$ at a cost of $O(r^3/P)$.

Let $Q=\{x_1=0,\ |x|\le r/16\}$, $N=|Q|$, $S=\sum_{x\in Q}\sigma_x$. Put
$$
 D_f=N^{-2}\operatorname{Cov}(S^2,X_f),\qquad
 t_r=N^{-2}\langle S^2\rangle\lesssim r^{-3/2}\sqrt{B_r}.
$$
Indeed per plane site sum $O(\sum_{j\le r}(j+1)g(j))=O(\sqrt{rB_r})$ and divide by $N\asymp r^2$.

In [Switching, (1)](Switching.md), average independently over $x,y\in Q$, and sum over $|u|\le r/16$, $v=u+e_2$. The diagonal $x=y$ is allowed by equality. The left side dominates $cA_r$ by the one-norm comparison. The first product on the right sums to at most $C B_r t_r$ by Cauchy–Schwarz. The kernel multiplying the mixed responses in the last sum is, up to $K_c$,
$$
 W(k)=\sum_{|u|\le r/16}G(u-k)G(u+e_2-k).
$$
It is $O(B_r)$ for $|k|<8r$ and $O(r^3g(D/2)^2)$ for $D\le |k|<2D$, $D\ge8r$.

For the nearby terms use all internal bonds of the cube of radius $16r$. Split the energy sum into the reflected halves $H,H'$ including edges touching the plane from either side, and the plane energy $H_0$. Since $S^2$ lies on the mirror, reflected Cauchy–Schwarz bounds $|\operatorname{Cov}(S^2,H)|^2$ by $\operatorname{Var}(S^2)\operatorname{Cov}(H,H')$. The latter covariance is $O(r^2 V(64r))$. At each displacement $z$ of lower endpoints there are at most $C r^2(1+|z|)$ placements crossing the plane and each covariance is at most $C(z)$ by GKS. The same bound holds for $\operatorname{Var}H_0$ by counting plane placements. The Wick bound gives $\operatorname{Var}S^2\le2\langle S^2\rangle^2$. Thus the nearby mixed response, including the direct term in the switching estimate, costs at most $C B_r r\sqrt{V(64r)}\,t_r$. This also absorbs the first product and gives the first term of (3).

For a distant shell partition the oriented bonds by a signed maximal coordinate of $k$, resolving ties consistently. Up to symmetry $k_1\ge D$. Reflect across $x_1=D/2$, using $\theta$ for that reflection. For $H$ the sum of the group's bond products,
$$
 |\operatorname{Cov}(S^2,H)|^2
 \le\operatorname{Cov}(S^2,\theta S^2)\operatorname{Cov}(H,\theta H).
$$
The first factor is at most $2N^4 g(D/2)^2$ by the four-spin Wick bound. The two copies of $Q$ have separation at least $D/2$, irrespective of the selected coordinate. The second factor is $O(D^3 E_D)$ by the displacement count, since the reflected displacements lie between $D/2$ and $8D$. Both reflection arguments follow in finite symmetric free volumes and pass to the limit at fixed scales. Multiply by $W$ and sum to get (3). For $D>P$ one may instead use $D_{\{k,l\}}\lesssim D^{-2}$ by the four-spin bound and $W(k)\lesssim r^3 D^{-2}$. The dyadic tail costs $O(r^3/P)$.

## 2. A smaller power in the diverging sum

Set $b=\delta/2$. Suppose the first sum of (1) were finite. Then $E_D=o(D^{-1+\delta})$, and $V(T)=o(T^\delta)$ by dominated convergence. The second term of (3) is $o(A_r)$, because
$$
 \sum_{D\ge8r} D^{1+b}g(D/2)^3
 \lesssim \sum_{D\ge8r}D^{1+b}\min\{g(r),C D^{-1-b}\}^3
 \lesssim g(r)^2 .
$$
Split at $D=(C/g(r))^{1/(1+b)}$ and sum two geometric progressions. The small factor is $\sup_{D\ge8r}\sqrt{D^{1-\delta} E_D}\to0$. Absorbing gives
$$
 A_r/B_r\lesssim\sqrt{V(64r)B_r/r}=o(1).                            \tag{4}
$$
By (2), $\log(B_{2r}/B_r)=o(1)$ on dyadic scales, so $B_r=r^{o(1)}$. Substitute this back into (4). The right side is now $O(r^{-(1-\delta)/4})$ for large $r$. Summability over dyadic scales makes $\log B_r$ bounded, contradicting §1. This proves the first assertion.

## 3. A power lower bound at every large cutoff

Take an integer $m$ large, $T=2^{32m}$, $P=2^{28m}$ and $r=2^j$ with $m\le j\le6m$. Suppose $V(T)\le c_* 2^{m\delta}$, for a small fixed $c_*>0$. For $8r\le D\le P$, $E_D\le 2V(T)/D$. Thus $D^{1-\delta}E_D\le2c_*$, and the same geometric sums as in §2 make the distant term through $P$ at most $C\sqrt{c_*} A_r$. The truncated tail relative to $A_r$ is $O(1/(P g(r)^2))=O(2^{-4m})$. Choosing $c_*$ small enough, absorb both terms. Uniformly on the interval,
$$
 A_r/B_r\lesssim\sqrt{V(T) B_r/r}\lesssim \sqrt{c_*}\,2^{-(j-m)\delta/2}.
$$
By (2) the logarithmic increments of $B$ have bounded sum on the whole interval. Thus $B_{2^{6m}}\lesssim_\delta B_{2^m}\lesssim_\delta 2^{m(1-\delta)}$. At $r=2^{6m}$ the preceding inequality before the last comparison gives
$$
 1\lesssim A_rB_r\lesssim\sqrt{V(T)/r}\,B_r^{5/2}
 \lesssim_\delta 2^{m(\delta-6+5(1-\delta))/2}\longrightarrow0 .
$$
This proves $V(2^{32m})> c_*2^{m\delta}$ for every sufficiently large $m$. Monotonicity fills the intervening radii, proving (1).

## 4. The remaining endpoint

If $C(z)$ were comparable to $(1+|z|)^{-4+\delta}$, both conclusions in (1) would hold but $\sum_z C(z)$ would be finite since $\delta<1$. This is a comparison sequence, with no assertion that it is an Ising covariance. The proof does not settle specific-heat divergence.

A sufficient next estimate can be read from (3). If $\sum_z C(z)<\infty$, then $V(T)=o(T)$ and $E_D=o(1)$. In the derivation of (3), a factor $r^{-(1-\delta)/2}$ on the first term and $D^{-(1-\delta)/2}$ inside the second sum would bring both to the smallness threshold of §2. For the near term one then has $A_r/B_r\lesssim\sqrt{V(64r)B_r/r^{2-\delta}}$ and the same two-stage argument applies. The statement concerns an improvement of the full inequality, since replacing a nonnegative summand by a smaller expression requires a proof. No such factors have been established.
