# Localizing a current inequality

**15 December 2026 · Proof for review**

This note supplies an estimate for [the first spatial moment](Energy.md). It localizes the switching argument of [Aizenman and Fernández, Section 5, especially (5.28)–(5.31)](https://webspace.science.uu.nl/~ferna107/papers/_86_Aiz_Fern_highd.pdf#page=42). The positions of the energy insertions matter here, so we give the argument in full.

On a finite graph $V$ take the zero-field ferromagnet with exponent $\sum_{e=kl}K_e\sigma_k\sigma_l$, each bond counted once. Write $G(x,y)=\langle\sigma_x\sigma_y\rangle$ and
$$
 D_{xy}(k,l)=\operatorname{Cov}(\sigma_x\sigma_y,\sigma_k\sigma_l).
$$
For distinct $x,y$ and any bond $uv$ we have
$$
 \boxed{\begin{aligned}
 G(x,u)G(v,y)\le{}&
 D_{xy}(u,v)+G(x,y)G(u,y)G(v,y)\\
 &+\sum_{(k,l):\,k\sim l}K_{kl}\,G(u,k)G(v,k)D_{xy}(k,l).
 \end{aligned}}                                                       \tag{1}
$$
The sum uses **both orientations** because a path can first enter a random set through either endpoint. This convention does not double the interaction in the Hamiltonian.

## 1. Conditioning on a source cluster

For vertex set $A$, $Z^A$ is the sum of $\prod_e K_e^{n_e}/n_e!$ over currents with odd-degree set $A$. Repeated vertices in source lists cancel in pairs. Put $Z=Z^\varnothing$ and write $\mathbb E^{a b,\varnothing}$ for independent currents with the indicated sources. It suffices to prove the result on connected graphs with positive couplings, using continuity otherwise. For an induced subgraph $W$ use $G_W(a,b)=0$ if either site is absent, and $G_W(a,a)=1$ when present.

Let $S$ be the component of $x$ in the union of currents with sources $xu,\varnothing$. It contains $u$, also for $u=x$. Define
$$
 Q(x,u;v,y)=G(x,u)\mathbb E^{xu,\varnothing} G_{V\setminus S}(v,y).
$$
This is the weight, normalized by $Z^2$, of currents with sources $xu,vy$ in which $x$ is disconnected from $y$. Indeed fixing $S$ forces all exiting edges to be empty. Inside $S$ keep its connected-current weight, and on the complement replace one sourceless weight by a $vy$ weight. The condition $v,y\notin S$ ensures the required disconnection. Equivalently one can expose the component of $y$ first.

By the pairing argument in [Current, §2](Current.md),
$$
 Q(x,u;v,y)\le D_{xy}(u,v).
$$
Concretely, switch $v,y$ to the first current to get sources $xyuv,\varnothing$ with $x$ disconnected from $y$. Removing the extra condition $v\leftrightarrow y$ can only increase the weight. The total disconnected weight is the covariance by switching $x,y$. The same argument works if $v=y$ or $u=x$ with a trivial path. If $v=x$ or $u=y$ the left side vanishes. All switching operations here can be proved by conditioning on the combined multigraph with distinguishable edge copies and exchanging their assignments along a fixed path of the union. See [Aizenman, Duminil-Copin and Sidoravicius, Lemma 2.2](https://arxiv.org/pdf/1311.1937).

## 2. A difference estimate on a fixed complement

Put $W=V\setminus S$. For $y\in W$,
$$
 G(v,y)-G_W(v,y)
 \le\sum_{\substack{k\in S,\ l\in W\\k\sim l}}
 K_{kl} G(v,k)G_W(l,y).                                             \tag{2}
$$
Use a first current on $V$ with sources $vy$, and a second one on $W$ with empty sources, normalized by $Z_V Z_W$. The mass having a $v$ to $y$ path within $W$ in the union equals $G_W(v,y)$ by switching on that path. If $v$ is absent from $W$ the mass is zero. On the remaining event take a simple path from $y$ to $v$ and its first exit $lk$. The initial path to $l$ lies in $W$. The exit edge belongs to the first current. Marking one copy of this edge and summing over choices only increases the weight. Removing it extracts $K_{kl}$ from the factorial weights and leaves a path from $y$ to $l$ within $W$. Switch along that path and discard the connection condition. The sources are now $vk$ on $V$ and $ly$ on $W$. This proves (2).

## 3. Changing which component is exposed

Multiply the difference in (2) by $G(x,u)$ and average over the random $S$ of §1. On $y\in S$, where (2) was not used, the contribution is
$$
 G(v,y)G(x,u)\Pr^{xu,\varnothing}(x\leftrightarrow y)
 =G(v,y)G(x,y)G(u,y).
$$
Indeed, switch $u,y$ on their connection. In the switched currents $x,y$ and $u,y$ are connected automatically.

For a fixed oriented exit $kl$ the other factor to bound is
$$
 G(x,u)\mathbb E^{xu,\varnothing}
  [\mathbf1_{\{k\in S\}}G_{V\setminus S}(l,y)].
$$
This is the normalized $xu,ly$ mass with $x$ disconnected from $y$ and $k$ in the component of $x$. Expose instead the component $T$ of $y$ in currents $ly,\varnothing$. The sources $x,u$ and the site $k$ must lie outside $T$. On that complement, $xu,\varnothing$ with $x$ connected to $k$ switches to $xk,ku$ without a restriction, by exchanging the sources $k,u$. Consequently the displayed factor equals
$$
 G(l,y)\mathbb E^{ly,\varnothing}
   [G_{V\setminus T}(x,k)G_{V\setminus T}(k,u)]
 \le G(k,u) Q(x,k;l,y)
 \le G(k,u) D_{xy}(k,l).
$$
The inequality uses GKS for the second factor and §1 with the other component exposed. Combining with the term $Q(x,u;v,y)$ from the surviving complement proves (1).

## 4. Infinite-volume use in dimension three

At $K\le K_c$ on the simple cubic lattice exhaust by free boxes. For fixed $x,y,u,v$ the summand at large $\|k\|_\infty$ in (1) is bounded by $C(1+\|k\|_\infty)^{-4}$, uniformly in the box. Indeed
$$
 0\le D_{xy}(k,l)\le G(x,k)G(y,l)+G(x,l)G(y,k)
$$
by the same pairing decomposition, and every finite free two-point function is bounded by its infinite critical value by GKS. Apply the [pointwise infrared bound](https://arxiv.org/pdf/2404.05700#page=3) to all four factors. Summability in dimension three justifies dominated convergence. Thus (1) holds at criticality, with the series summed over the infinite lattice. The subsequent argument in [Energy](Energy.md) averages only over finite sets before estimating that series.
