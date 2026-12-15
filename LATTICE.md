# Free-state current and gradient inequalities

**15 December 2026 · third verification package**

[Root statements](StrictIsing.lean) · [Lean audit](checks/axioms.log) · [Geometric construction](SPHERES.md) · [Literature](PRIOR_ART.md)

## Result and scope

Take the induced nearest-neighbour graph of each cubic box with free boundary. The dimensionless Hamiltonian is
$$
 \beta H(\sigma)=-K\sum_{\{u,v\}\in E}\sigma_u\sigma_v,\qquad \sigma_u\in\{-1,1\}.
$$
Each unordered bond appears once. The library uses $J=1$, external field zero and $\beta=K$. We use the free limit along its cubic exhaustion. Write $G_{uv}=\langle\sigma_u\sigma_v\rangle$ and
$$
 J_{abcd}=\tfrac12\big(G_{ab}G_{cd}+G_{ac}G_{bd}+G_{ad}G_{bc}
                  -\langle\sigma_a\sigma_b\sigma_c\sigma_d\rangle\big).
$$
Here $J_{abcd}$ is half the negative fourth cumulant. Repeated marks cancel in pairs in the spin products.

**Theorem 1** (`diagram_free` and `one_bubble_free`). For every $K>0$, any four sites including coincidences, and every finite $U\subset\mathbb Z^3$, put
$$
 P_{ab}(z,y)=G_{zy}(G_{az}G_{by}+G_{ay}G_{bz}),\qquad
 S=\sum_{z\in U}G_{az}G_{bz}G_{cz}G_{dz}.
$$
Then $J_{abcd}\ge0$ and
$$
 S^2\le J_{abcd}\sum_{z,y\in U}\!
    \big[P_{ab}(z,y)P_{cd}(z,y)+P_{ac}(z,y)P_{bd}(z,y)\big].
$$
In particular, if all four rows on $U$ lie in $[m,h]$ with $m\ge0$, then
$$
 |U|^2m^8\le 8J_{abcd}h^4\sum_{z,y\in U}G_{zy}^2.
$$
This is a fixed-mark bound with an arbitrary finite observation set. It does not assert Huang's full integrated or selected-scale non-Gaussianity theorem. Neither the finite-current representation nor criticality is a premise of Theorem 1.

**Theorem 2** (`comparison_free` and `gradient_pointwise`). Write $G(z)=G_{0z}$. For every $K\ge0$, integer $r\ge1$ and $\|y\|_\infty\le\lfloor r/3\rfloor$,
$$
 \|z\|_\infty\ge r\Longrightarrow G(z)\le G(y),\qquad
 \|z\|_\infty\ge8r\Longrightarrow r\,|G(z+e_j)-G(z)|\le4G(y)
$$
for every coordinate $j$. Lean takes an explicit coordinate $i$ witnessing $|z_i|\ge8r$. The comparison value is at the inner scale. This is an absolute difference estimate and gives no uniform relative derivative bound with $G(z)$ on the right.

**Consequence** (`spatial_compact_free` and `spatial_obstruction`). The family of normalized spatial limits in [Spatial](StrictIsing/Spatial.lean) is compact on punctured space in the topology of locally uniform convergence. Failure of the uniform relative bubble inequality implies a nonzero member $f$ with $f(x)\ge1/9$ for $0<\|x\|_\infty\le1/12$. Compactness alone permits the family to be empty. Neither theorem assumes a Fourier representation.

## Why the current construction applies to the actual model

1. **One expansion for all four replicas.** [Words](StrictIsing/Words.lean), [Parity](StrictIsing/Parity.lean) and [BoxWords](StrictIsing/BoxWords.lean) expand a product of four spin moments in the edges of the induced graph. A term is an ordered word of $n$ edges and a colour in $(\mathbb Z/2)^2$ at each position. Repeated letters are distinct by position. Assign a word the weight
   $$
     w_n=\frac{2^{4|V|}}{Z(K)^4}\frac{K^n}{n!}.
   $$
   Summing the character over the four configurations leaves exactly those colourings whose four odd-degree sets equal the four sources. Grouping by multiplicities would cancel the common factorial by multinomial counting. No extra factorial occurs in the word representation. The argument includes the empty word. The equalities in Lean are convergent `HasSum` identities, without truncating the Taylor series.
2. **Fixed total.** [Huang's port](StrictIsing/Huang.lean) supplies the fixed-word colour comparisons and switches. [Allocation](StrictIsing/Allocation.lean) constructs the two assignment sets and their common first visit count. Expanding the square counts ordered pairs $(z,y)$, diagonal included. [Reindex](StrictIsing/Reindex.lean) gives countable data in the format of [Current](StrictIsing/Current.lean).
3. **Support laws.** For a mask $D\subseteq E$, let $F_D(A)$ be the sum of $\sigma_A\exp(K\sum_{e\in D}\sigma_e)$ divided by the **full** partition function $Z(K)$. [Restricted](StrictIsing/Restricted.lean) proves the masked word identity. [Atoms](StrictIsing/Atoms.lean) defines the mass $\mu_{A,B}(H)$ on exact occupied-edge sets by
   $$
       \sum_{H\subseteq D}\mu_{A,B}(H)=F_D(A)F_D(B).
   $$
   Finite subtraction determines the mass uniquely. [Transfer](StrictIsing/Transfer.lean) and [Groups](StrictIsing/Groups.lean) use rectangular masks to prove product factorization for the two groups after summation. The groups need not be independent at fixed word. [Single](StrictIsing/Single.lean) identifies these atoms with nonnegative sums, proves forced connection for a pair of sources and proves switching on each support.
4. **The exposed component.** Abbreviate $\{a\}\mathbin{\triangle}\{b\}$ by $ab$. Use $g=G_{zy}$, $H_4=\langle\sigma_a\sigma_b\sigma_z\sigma_y\rangle$ and $E=\{a\not\leftrightarrow z\}$. Write
   $$
     A=\mu_{zy,ab}(E),\quad B=\mu_{zy,ab\triangle zy}(E),\quad
     V=\mu_{\varnothing,ab}(a\leftrightarrow z,\ a\leftrightarrow y).
   $$
   All quantities in this step are finite-volume masses. [Meeting](StrictIsing/Meeting.lean) and [TwoVisit](StrictIsing/TwoVisit.lean) give $V+B=gH_4$ and $A=G_{ab}g-J_{abzy}$. To control the remainder, expose the component of $a$ and its internal support. On a contributing mixed term the component contains $b$ and excludes both $z,y$. After summing the exterior, the three contributions with zero, one and two exterior insertions are proportional to $1,q,q^2$ for a common exterior correlation $q$. The proof uses a finite spin exchange across the cut and uniqueness of the support masses. Thus the remainder on these pieces is a nonnegative multiple of $(g-q)^2$. The remaining pieces contribute nonnegative terms. See [Cluster](StrictIsing/Cluster.lean), [Cut](StrictIsing/Cut.lean), [AtomCut](StrictIsing/AtomCut.lean) and [Variance](StrictIsing/Variance.lean). This proves
   $$
       0\le G_{ab}g^2-2gA+B,\qquad 0\le V\le P_{ab}(z,y).
   $$
   Substituting the two identities gives the second inequality directly. There is no division by a possible zero connection probability.
5. **Exhaustion.** [Assemble](StrictIsing/Assemble.lean) gives the finite data in every box containing the observations and marks. Fixed-total comparison, weighted Cauchy–Schwarz and the preceding two-visit estimate yield the finite diagram. Fix $U,a,b,c,d$ as the box grows. The two- and four-point functions converge by the upstream free-volume results. Only finite sums and products remain in the inequality, so [`limit_diagram`](StrictIsing/Current.lean) passes it to the free state. The proof does not interchange a limit with a sum over a growing $U$ or require an infinite-volume current measure.

## How the gradient follows

[MirrorOrder](StrictIsing/MirrorOrder.lean) proves near-side order by a finite disagreement-spin exchange and positivity, then uses exhaustion independence. [Planes](StrictIsing/Planes.lean) constructs the axial and diagonal reflections. [Comparison](StrictIsing/Comparison.lean) uses axial steps to decrease individual absolute coordinates and diagonal comparisons to concentrate a vector's one-norm on one axis. This proves the inner-box comparison.

For a transverse displacement $u$, use the layer profile
$$
 q_n=2G(2n,0)+G(2n,u)+G(2n,-u).
$$
Site reflection positivity applied to the difference of two sums of spins on layers $n$ and $n+2$ gives $2q_{n+1}\le q_n+q_{n+2}$. Every individual correlation decreases longitudinally. Hence a single forward drop between layers $2n$ and $2n+2$ is bounded by the total drop $q_n-q_{n+1}$. Convexity yields
$$
 r(q_n-q_{n+1})\le q_{n-r}-q_n\le4M
$$
when $n\ge2r$ and the correlations at distances at least $r$ in one coordinate are bounded by $M$. Diagonal order bounds a transverse step by longitudinal drops. Inversion handles reversed edges. Taking $M=G(y)$ gives Theorem 2. At $K=0$ off-diagonal correlations vanish.

[Gradient](StrictIsing/Gradient.lean) also gives the normalized mesh estimate directly. At a nonzero continuum point choose $x_i\ne0$ and $d=|x_i|/20$. In the corresponding local box the eventual one-step bound is $84/(d^2R_n)$ for $G_{K_n}/h_n$. This is enough for the compactness argument. Only the first difference has been proved here.

## What remains

The most direct root theorem is `power_from_analysis (fourier : FourierInput) (newton : NewtonInput)`. See [the detailed Fourier obligations](FRONTIER.md) and [the new finite sufficient condition for the Newton input](SPHERES.md). The latter gives the alternative `power_from_spheres`. Neither pair of premises has been discharged in Lean.

The real number $K_\chi$ is defined by a real supremum in [Decay](StrictIsing/Decay.lean). [Endpoint](StrictIsing/Endpoint.lean) handles $K_\chi\le0$ by the independent state or an empty range of couplings. This removes a logical premise from the implication. It does **not** prove the set defining that supremum is bounded above or that $0<K_\chi=K_c$. Those issues matter for applying the implication to a physical critical point. No numerical enclosure or arithmetic claim about $K_c$ is obtained here.
