# A fourth-cumulant lower bound on scales with a small bubble

**Proof for review · 15 December 2026**

This note supplies the non-Gaussian input. The four-colour method and its application to record scales come from [the 12 December Hexagon preprint, §§3–5](https://hexagonmath.org/pdf/2612.01421#page=5). We derive the needed special case below using a non-optimal constant, without assuming the preprint's conclusions or invoking its subsequent scaling-limit argument. The two-visit estimate below is also [Aizenman and Duminil-Copin, (A.11)](https://arxiv.org/pdf/1912.07973#page=50).

## 1. Statement

Use the zero-field nearest-neighbour Ising ferromagnet with spins $\pm1$ and exponent $K\sum_{\{x,y\}}\sigma_x\sigma_y$ once per bond on $\mathbb Z^3$. Write $G(a,b)=\langle \sigma_a\sigma_b\rangle$, $G(a)=G(0,a)$, $|a|=\|a\|_\infty$, $X_r=\sum_{|a|\le r}G(a)$ and $g_R=X_R/R^3$. For the three partitions of four labelled sites into two pairs, define
$$
 J(a_1,a_2,a_3,a_4)
 =\tfrac12\left(\sum_{ij|kl}G(a_i,a_j)G(a_k,a_l)
                    -\left\langle\prod_{i=1}^4\sigma_{a_i}\right\rangle\right).
$$
Thus the connected fourth cumulant is $-2J$.

**Lemma.** Take any sequence $R\to\infty$ in the critical state, or in zero-field subcritical states possibly depending on $R$, on which, for fixed $M<\infty$ and $\gamma>3/2$,
$$
 X_s\le M(s/R)^\gamma X_R\qquad (1\le s\le R).                     \tag{1}
$$
For each fixed $L$ there is $c_L>0$ depending only on $L,M,\gamma$ such that for every sufficiently large such $R$,
$$
 \boxed{J(a_1,a_2,a_3,a_4)\ge c_L g_R^2
       \quad\text{if}\quad \max_{i,j}|a_i-a_j|\le LR.}             \tag{2}
$$
There is no lower separation requirement. Smearing any of the four marks against nonnegative probability weights in the prescribed region preserves (2). In particular one may approach a collinear quartet.

## 2. A finite graph inequality

Work on a finite zero-field ferromagnetic graph. Denote the current partition sum for empty sources by $Z$, with current weights $\prod_e K_e^{n_e}/n_e!$. A colour denotes one current. In a union of two currents, exchanging colours on a fixed path changes each boundary by its two endpoints. At fixed labelled edge total the exchange preserves counting measure. Repeated source marks are reduced modulo two.

For distinct $a_1,\ldots,a_4$ let $U$ be any set of observation vertices disjoint from these four. Suppose
$$
 0\le m\le G(a_i,z)\le h\quad(i=1,\ldots,4,\ z\in U).
$$
We will prove
$$
 |U|^2m^8\ \le\ 8J(a_1,a_2,a_3,a_4) h^4 \sum_{z,w\in U} G(z,w)^2. \tag{3}
$$

### 2.1 A count at fixed total

Fix a labelled multigraph of copies of edges with odd sites precisely the four marks. For four colours let $L_0$ count assignments with all four sources in colour one. Let $R_\pi$ count assignments with the two pairs of $\pi$ in colours one and two, the pair of mark one in the first. All unused colours have empty boundary. Let $T$ count the latter assignments where all marks are connected using the first two colours.

Fixing the last two colours leaves a graph on which each feasible allocation of the prescribed parities in the first two colours has the same count. Indeed exchanging the two colours on a subset of edges gives a bijection for any change of the first parity of even size in every component. If all marks are together each choice is feasible, and if split only one pairing is feasible along with the all-in-one choice. Thus $T$ is independent of the pairing, $B_\pi=R_\pi-T\ge0$ and $L_0=T+\sum_\pi B_\pi$.

We need the combinatorial inequality
$$
 L_0^2\le\sum_\pi R_\pi^2 .                                         \tag{4}
$$
Here are details of the sign calculation giving it. Index colours and separately the four marks by $F=\mathbb F_2^2$. Write $Q(i)=i_1i_2$, $Pi=(i_2,i_1)$, $O_{ip}=(-1)^{Q(i)+i\cdot p}/2$. At each vertex choose two independent lists of independent symmetric signs $s_p,t_p$, independently across vertices. For $h,i\in F$ let
$$
 V_{h,i}=\sum_p O_{ip}s_p t_{p+h}.
$$
Every mixed monomial in the sixteen $V$'s has nonnegative mean. To verify this, write the sign exponents of $s_p,t_p$ respectively as $aQ(p)+u\cdot p+c$ and $bQ(p)+v\cdot p+d$ over $\mathbb F_2$. These are the unique representations of arbitrary functions on the four inputs, so all coefficients are uniform and independent. Put $\lambda=u+v$, $A=v+b\lambda$, $D=c+d+Q(\lambda)$. Conditional on $a,b$, the variables $\lambda,A,D$ are independent uniform. Using $Q(p+h)=Q(p)+Q(h)+p\cdot Ph$ and the four-term Walsh sum of $(-1)^{Q(p)}$ gives
$$
 V_{h,i}=\begin{cases}
 2\mathbf1_{\{i=\lambda+bPh\}}(-1)^{A\cdot h+D},&a=b,\\
 (-1)^{P\lambda\cdot i+A\cdot h+D+b\,i\cdot h},&a\ne b .
 \end{cases}
$$
In the first case fix $\lambda,b$ and average over $A,D$. In the second case average over $b,\lambda,A,D$, which are jointly uniform given $a\ne b$. The surviving products all have positive sign.

Take the product of $V(x)\cdot V(y)$ over all edge copies, multiplied by one insertion $V_{0,i}$ at each mark indexed by $i$. Its expectation is nonnegative by the monomial calculation. Orthogonality of $O$ also writes each edge factor as
$$
 \left(\sum_p s_p(x)s_p(y)\right)\left(\sum_q t_q(x)t_q(y)\right).
$$
Expansion now counts two independent colourings of the same labelled edges with identical boundary assignments at the marks. Each inserted colour must appear an even number of times. The coefficient for all four equal after summing the common colour is $\sum_p\prod_i O_{ip}=-1/4$. For each given pairing, allowing any colours for the two pairs gives zero by row orthogonality. Excluding equal colours therefore gives $1/4$. The expectation equals $(\sum_\pi R_\pi^2-L_0^2)/4$, proving (4).

Consequently $\sum_{\pi<\rho}B_\pi B_\rho\le T^2$ by expansion. Choose the two pairings $12|34,13|24$ and label their counts $R_0,R_1$. Then
$$
 R_0R_1\le T(R_0+R_1).                                              \tag{5}
$$

### 2.2 Visits and summation

On the same fixed total let $S_z$ count assignments whose colour $i$ has sources $a_i,z$. In an assignment counted by $R_\pi$ group each source colour with one empty-boundary colour. In each of the two groups there is a component containing its pair. Call $N_\pi$ the number of sites of $U$ belonging to both marked components. Then
$$
 S:=\sum_{z\in U} S_z=\sum_{\text{assignments of }R_\pi} N_\pi.
$$
Indeed, a pair and an empty colour can be changed to one source from each endpoint to $z$ precisely when $z$ belongs to that component. A path exchange within the group is a bijection. The groups' colours can then be relabelled to match the four specified marks. Write $Q_\pi$ for the sum of $N_\pi^2$ over these assignments. Then $S^2\le R_\pi Q_\pi$ and (5) gives $S^2\le T(Q_0+Q_1)$ by adding the two bounds for $S^2/R_\pi$. A zero denominator forces $S=0$.

Sum over totals with multiplicities $n_e$ using weights
$$
 w=Z^{-4}\prod_e K_e^{n_e}/n_e!.
$$
Labelling copies supplies precisely the multinomial factors for four independent current sums. We obtain $\sum wS=\sum_{z\in U}\prod_i G(a_i,z)$ and $\sum wT=J$, the latter by $2T=\sum R_\pi-L_0$. Cauchy–Schwarz gives
$$
 \left(\sum_{z\in U}\prod_iG(a_i,z)\right)^2\le J\sum w(Q_0+Q_1).    \tag{6}
$$
After summation over totals each pairing gives two independent groups. For one group with sources $ab,\varnothing$ let $C$ be its marked component and $G'$ the correlation in the induced complement, zero for absent sites. With $g=G(z,w)$ and $z,w\in U$,
$$
 G(a,b)\Pr(z,w\in C)
 \le g\{G(a,z)G(b,w)+G(a,w)G(b,z)\}.                              \tag{7}
$$
For completeness, conditioning on $C$ leaves independent sourceless currents on its complement. Switching $z,w$ shows their conditional probability of connection outside $C$ is $G'(z,w)^2$. In the original union the total connection probability multiplied by $G(a,b)$ is $g\langle \sigma_a\sigma_b\sigma_z\sigma_w\rangle$, by switching the pair. Moreover $G(a,b)\mathbb E G'(z,w)=G(a,b)g-J(a,b,z,w)$, since replacing one exterior sourceless current by one with sources $z,w$ counts exactly the disconnected part of the $ab,zw$ product. The connected part equals $J$ by the two-colour pairing count from §2.1, with no extra colours needed. Subtract the exterior probability and expand the square to obtain the right side of (7) minus $G(a,b)\mathbb E[(g-G'(z,w))^2]$. For $z=w$ one may instead switch along the path from $b$ to $z$, giving $G(a,b)\Pr(z\in C)=G(a,z)G(b,z)$. These calculations can first be done with all couplings positive on a connected graph and extended by continuity.

For each of our two pairings and each $z,w$, the two factors from (7) are at most $2h^2G(z,w)$ each. Thus $\sum w(Q_0+Q_1)\le8 h^4\sum_{z,w\in U}G(z,w)^2$, proving (3). All its quantities are spin moments or finite sums thereof, so (3) passes to a free limit for every fixed choice of sites.

## 3. Application on regular scales

Spatial reflection gives $G(|x|_1e_1)\le G(x)\le G(|x|e_1)$. Write $g(n)=G(ne_1)$. We also use that $g$ decreases and is log convex. Cauchy–Schwarz gives $g(n)^2\le g(n-1)g(n+1)$ by applying the reflected bilinear form to spins at $0,-e_1$. Indeed reflection in $x_1=(n-1)/2$ sends $0$ to $(n-1)e_1$ and $-e_1$ to $ne_1$. Site reflections follow by conditioning, and for half-integer reflection expand bonds crossing the plane as $\cosh K(1+\tanh K\,\sigma_x\sigma_{\theta x})$. See [Aizenman and Duminil-Copin, §5](https://arxiv.org/pdf/1912.07973#page=26) for the spin comparisons and transfer representation.

For $1\le s\le R$, the $\ell^1$ ball of radius $s$ gives $g(s)\lesssim X_s/s^3$, whence
$$
 g(s)\lesssim g_R(R/s)^{3-\gamma}.
$$
We may decrease $\gamma$ into $(3/2,2]$. Also $X_R\gtrsim R^\gamma$ by (1) at $s=1$. Counting dyadic shells up to $R$ and using monotonicity beyond $R$, we have for each fixed $A\ge1$
$$
 \sum_{|z|\le AR}G(z)^2\lesssim_A R^3 g_R^2.
$$
Indeed the fraction contributed by a shell of radius $s\le R$ is at most a constant times $(s/R)^{2\gamma-3}$, and the term at zero is absorbed.

Choose a fixed small $\delta>0$ with $M\delta^\gamma<1/2$. By (1), at least half the mass $X_R$ lies beyond radius $n=\lfloor\delta R\rfloor$. Hence $g(n)\gtrsim g_R$, and $g(\lfloor n/2\rfloor)\lesssim g_R$ by the preceding estimate. Log convexity bounds every subsequent slope of $\log g$ below by $-C/R$. It follows that $G(x)\gtrsim_A g_R$ for $|x|\le AR$, including the points closer than radius $n$. On any annulus $cR\le |x|\le AR$ with $c>0$ fixed we also have $G(x)\lesssim_c g_R$.

Translate the quartet to place $a_1=0$ and take $U$ to be a cube of radius $R$ centered at $\lceil (L+3)R\rceil e_1$. All four rows on $U$ lie between $c_Lg_R$ and $C_Lg_R$, and $\sum_{z,w\in U}G(z,w)^2\lesssim |U|R^3g_R^2$. Inequality (3) gives $J\gtrsim_L |U|g_R^2/R^3\gtrsim_L g_R^2$ for distinct marks. If two marks coincide, $J(a,a,b,c)=G(a,b)G(a,c)$ gives the same conclusion directly. This proves (2).

The proof uses the preprint's combinatorial insight, with the finite argument given here to make the deduction separately checkable. No novelty is claimed for (2).
