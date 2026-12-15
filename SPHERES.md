# A finite spherical construction for the Newton tests

**Proof status.** [Spheres](StrictIsing/Spheres.lean) proves `newton_of_spheres : SphereInput → NewtonInput`. This note gives a paper argument for `SphereInput` for review. **The existence of the finite quadratures and their assembly into `SphereData` have not been formalised.** The Fourier hypotheses in [Continuum](StrictIsing/Continuum.lean) are independent of this construction.

The argument replaces smooth cutoffs by a finite sequence of spherical means. It uses the classical harmonic mean-value property and finite-dimensional convexity. See [Muller's walk on spheres](https://doi.org/10.1214/aoms/1177728169) for the probabilistic antecedent. No random sampling or estimate of an unknown tail is required.

## The finite target

Coordinates are numbered $0,1,2$ and $\rho(x)=(x_0^2+x_1^2)^{1/2}$. The three marks are collinear on axis 2. A grid site $z$ represents $z/R$. Fix
$$
 0<\delta<r_0=3/16<T,\qquad N\in\mathbb N,\quad N\ge1.
$$
We must supply constants $0<d\le L$, $L\ge3$, and for every sufficiently large real $R$ a finite tree, a grid assignment, and four signed lists in `SphereData`. The constants may depend on $\delta,T,N$, never on $R$. The tree conditions concern the first $N$ generations, including their total masses and two moments. The lists must telescope on *every* grid function. At each reflected target their exact kernel values must cancel, with pointwise error at most $L/R$ relative to the grid kernel. Here the error is an absolute difference of inverse distances.

Take
$$
 d=\delta/8,\quad M=1+NT/4,\quad
 L=\max(3,2N,2M+2,32/\delta^2),\qquad R\ge16/\delta .
$$
Use the deterministic rounding $q_R(x)_j=\lfloor R x_j\rfloor$. The displacement in scaled coordinates is at most $\sqrt3/R$. The starting point $a=(3/16,0,0)$ rounds into `core R` since $\lfloor3R/16\rfloor\ge R/8$ and $\lfloor3R/16\rfloor\le\lfloor R/4\rfloor$.

## Replacement and the four mirrors

Start with mass one at $a$. A point $x$ is active when $\delta<\rho(x)<T$. Otherwise retain it with its mass, without further change. At an active point consider the sphere of radius $\rho(x)/4$ about $x$. Choose a transverse axis $j\in\{0,1\}$ with largest $|x_j|$, breaking ties by the smaller index, and the sign $s$ of $x_j$. Use the corresponding one of four lists. The whole closed ball satisfies
$$
 s u_j\ge (1/\sqrt2-1/4)\rho(x)>5\delta/12.
$$
Its rounded points have signed coordinate greater than $\delta/3$ after division by $R$. The grid mirror lies at $z_j=m=s\lceil\delta R/8\rceil$. Its scaled absolute offset lies in $[\delta/8,3\delta/16]$. Thus the signed coordinate of every reflected grid target from that list is at most $2(3\delta/16)-\delta/3=\delta/24$. Both the exact and the rounded source points are at distance at least $\delta/4$ from every such target.

At depth at most $N$ each point has norm at most $3/16+NT/4$, so each scaled rounded point has norm less than $M$. Reflection in its assigned plane reduces or preserves its norm since it is on the outer side. Hence a finite target list can be fixed **before any choices of children**. For each patch take every lattice site $v$ with $|v/R|\le M+1$ and $s v_j/R\le\delta/24$. This also works for an empty patch. In particular every required reflected distance is between $d$ and $L$.

## Exact positive quadratures

For each active parent take the continuous vector-valued map on its sphere whose entries are
$$
 \log\rho(u),\qquad \rho(u)^2,\qquad |u-v/R|^{-1}
       \quad\text{for all the preselected targets of that patch}.
$$
The ball avoids the axis and every target. The first entry is harmonic because it is the two-dimensional logarithmic potential extended constantly in coordinate 2. Each last entry is harmonic by the three-dimensional Newton kernel identity. The normalized spherical averages of these entries equal their center values. For the middle entry, the average of each displacement coordinate is zero and the average of each squared coordinate is one third the squared radius, by symmetry and their fixed sum. Its average is $\rho(x)^2+\rho(x)^2/24$.

The average vector lies in the convex hull of the image. Indeed it is a limit of finite convex combinations by uniform continuity, and the convex hull of a compact set in finite dimensions is compact by Carathéodory's theorem. Choose a finite convex representation and use its coefficients times the parent's mass as the children's masses. This matches all entries simultaneously. No uniform bound on the number of children as $R$ varies is needed.

After $N$ levels, enumerate nodes by distinct natural labels, allowing a stopped node to persist. The mass at each level is one, active mass is nonincreasing, the log moment is preserved, and the squared-radius moment increases by at least $\delta^2/24$ times active mass. After a step from an active parent the transverse radius lies between $3\delta/4$ and $5T/4$. Thus every node stays away from the axis after rounding. Its distance from the farther outer mark is at most $M+1$. If its terminal radius is at least $T$, one transverse coordinate has scaled absolute value after rounding at least $T/\sqrt2-1/R\ge T/2$. These are the tree and terminal support requirements.

## Exact telescope and kernel error

For each active replacement put the **parent with positive mass and all its children with negative masses in the parent's list**. Each list has total variation at most $2N$. Give occurrences distinct labels even when their rounded sites coincide. For any grid function $f$ the four lists sum to
$$
 f(q_R(a))-\sum_{v\text{ at level }N}w_v f(q_R(x_v)).
$$
The same rounding map occurs at both appearances of every internal node. Stopped nodes contribute zero change. Coincidences, even between positive and negative terms, preserve the identity.

At a required target $v$, use $g(u)=|u-v/R|^{-1}$ for every occurrence in that list. Each replacement has weighted sum zero by the quadrature. By the reverse triangle inequality and both distance lower bounds,
$$
 \left|\frac{1}{|q_R(u)/R-v/R|}-g(u)\right|
 \le\frac{16\sqrt3}{\delta^2 R}\le\frac LR .
$$
This supplies the last kernel field. All choices involve only finite sets at a given scale. The full proof of these existence statements in Lean remains work for a future revision.

## Which implications Lean checks

* [Stopping](StrictIsing/Stopping.lean) chooses $T,\delta,N$ in that order of dependence for a requested cost $\varepsilon>0$. If $p_{\rm low}$ is the final mass at $\rho\le\delta$ and $p_{\rm act}$ the final active mass, it proves
  $$
  p_{\rm low}\log\frac{5T}{4\delta}\le\log\frac{5T}{4r_0},
  \qquad
  N\,\frac{\delta^2}{24}p_{\rm act}\le(5T/4)^2.
  $$
  The three costs are bounded by $2p_{\rm low}$, $2p_{\rm act}$ and $2/T$. Each is at most $\varepsilon/3$ with the chosen parameters. Overlap between the positive atom and the negative terminal law is permitted by `NewtonTest`.
* [PatchPlane](StrictIsing/PatchPlane.lean) verifies the plane and six-site separation for transverse lattice mirrors. [Packet](StrictIsing/Packet.lean) proves that pushing signed weights to grid sites preserves sums and cannot increase total variation. It controls the rounded potential by variation times the kernel error. [Potential](StrictIsing/Potential.lean) passes from uniform potential cancellation to the required reflected double sum. Its alternative finite-net criterion is not needed for this particular construction.
* [Spheres](StrictIsing/Spheres.lean) assembles the estimates for any sequence of positive radii tending to infinity. The first finitely many terms can use a certificate at a larger radius, since the relevant requirements hold eventually. The positive weight is the root atom. The negative weight is the pushed terminal law. [Newton](StrictIsing/Newton.lean) then connects the test to the spin argument using the free-state inequalities proved in [the root module](StrictIsing.lean).

A useful first formalisation target is the following local quadrature lemma. For every $x$ of positive transverse radius and finite set of points outside its closed ball of radius $\rho(x)/4$, find finitely many sphere points and nonnegative weights summing to one which reproduce $\log\rho(x)$, $25\rho(x)^2/24$, and all the center Newton potentials. It is independent of the Ising model, the lattice and the stopping parameters.
