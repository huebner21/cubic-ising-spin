# A finite spherical construction for the Newton tests

[Construct](StrictIsing/Construct.lean) proves both `sphere_free : SphereInput` and `newton_free : NewtonInput` without hypotheses. This note describes the finite construction used in [the proof](PROOF.md). The geometry is related to [Muller's walk on spheres](https://doi.org/10.1214/aoms/1177728169). The proof uses exact positive atomic measures with a deterministic bound on the terminal cost. It needs no random sampling.

## The finite target

Coordinates are numbered $0,1,2$ and $\rho(x)=(x_0^2+x_1^2)^{1/2}$. The three marks are collinear on axis 2. A grid site $z$ represents $z/R$. Fix
$$
 0<\delta<r_0=3/16<T,\qquad N\in\mathbb N,\quad N\ge1.
$$
We must supply constants $0<d\le L$, $L\ge3$, and for every sufficiently large real $R$ a finite tree, a grid assignment, and four signed lists in `SphereData`. The constants may depend on $\delta,T,N$, never on $R$. The tree conditions concern the first $N$ generations, including their total masses and two moments. The lists must telescope on *every* grid function. At each reflected target their exact kernel values must cancel, with pointwise error at most $L/R$ relative to the grid kernel. Here the error is an absolute difference of inverse distances.

The implementation takes
$$
 d=\delta/8,\quad W=2+NT,\quad L=\max(8W,2N,2/d^2),\qquad R\ge\max(16,16/\delta).
$$
Round by $q_R(x)_j=\lfloor R x_j\rfloor$. The displacement in scaled coordinates is at most $\sqrt3/R$. The starting point $a=(3/16,0,0)$ rounds into `core R` since $\lfloor3R/16\rfloor\ge R/8$ and $\lfloor3R/16\rfloor\le\lfloor R/4\rfloor$.

## Replacement and the four mirrors

A point $x$ is active when $\delta<\rho(x)<T$. Otherwise retain it with its mass. At an active point consider the closed ball of radius $\rho(x)/4$ about $x$. Choose a transverse axis $j\in\{0,1\}$ and sign $s$ with $s x_j\ge2\rho(x)/3$. This selects one of four patches. Every point $u$ of that ball satisfies $s u_j\ge5\rho(x)/12$. The grid mirror lies at $z_j=s\lceil\delta R/8\rceil$. Its scaled absolute offset lies in $[\delta/8,3\delta/16]$. The rounded points are at scaled height at least $d$ on the outer side. Every reflection of an outer lattice point is at least $d$ from the entire closed ball in scaled coordinates.

Every node through generation $N$ has norm at most $3/16+NT/4$. The rounded point is in the cube of lattice radius $\lceil W R\rceil$. Hence for each patch one may fix a **finite** set of poles before choosing any children. Take the reflected images of all outer-side sites in this cube, divided by $R$. These include the reflected sites that will occur in that patch's signed test. [PatchGrid](StrictIsing/PatchGrid.lean) and [TerminalGrid](StrictIsing/TerminalGrid.lean) give the height, separation and terminal support bounds.

## Positive quadrature without a surface integral

At parent $x$ use the vector of functions
$$
 \log\rho(u),\qquad \rho(u)^2-\tfrac23|u-x|^2,\qquad
 |u-y|^{-1}\quad\text{for each preselected pole }y.
$$
[Trace](StrictIsing/Trace.lean) verifies by coordinate second differences that each has zero Laplacian in the ball. Suppose the vector at the center fell outside the convex hull of its boundary values. The hull is compact by finite-dimensional convexity. A separating functional gives a linear combination $v$ with $v(x)$ strictly larger than its maximum on the sphere. Add $\epsilon |u-x|^2$ for sufficiently small $\epsilon>0$. A maximum on the closed ball occurs in the interior, where each symmetric coordinate second difference is nonpositive. Their limiting sum is $6\epsilon>0$, a contradiction.

Thus one finite probability distribution on the sphere matches every center value exactly. Since $|u-x|^2=\rho(x)^2/16$ there, the expected $\rho(u)^2$ is $25\rho(x)^2/24$. See [CompactHull](StrictIsing/CompactHull.lean), [MaxQuad](StrictIsing/MaxQuad.lean) and [LocalStep](StrictIsing/LocalStep.lean). The number of points need not be uniform in the grid.

## Telescope and rounding

[Evolution](StrictIsing/Evolution.lean) starts at $a$ with mass one, propagates the finite distributions and adds masses at coincident points. The active mass is nonincreasing, the log moment is preserved and the squared transverse moment increases by at least $\delta^2/24$ times active mass. After an active step the transverse radius lies between $3\delta/4$ and $5T/4$. At terminal radius at least $T$, one rounded transverse coordinate has scaled absolute value at least $T/2$.

[Charge](StrictIsing/Charge.lean) puts the mass of each active parent minus its weighted children into its patch. Each patch has total variation at most $2N$. Summing all four patches cancels every intermediate law, even after rounding or merging equal sites. The result on every function is its value at the rounded root minus its average under the rounded terminal law. At each preselected pole the **unrounded** Newton sum on its patch vanishes. The reverse triangle inequality and the two separation bounds give the error
$$
 \left|\frac{1}{|q_R(u)/R-y|}-\frac{1}{|u-y|}\right|\le \frac{2}{d^2R}\le\frac LR .
$$

## Stopping and use in the spin proof

* [Stopping](StrictIsing/Stopping.lean) chooses $T,\delta,N$ in that order of dependence for a requested cost $\varepsilon>0$. If $p_{\rm low}$ is the final mass at $\rho\le\delta$ and $p_{\rm act}$ the final active mass, it proves
  $$
  p_{\rm low}\log\frac{5T}{4\delta}\le\log\frac{5T}{4r_0},
  \qquad
  N\,\frac{\delta^2}{24}p_{\rm act}\le(5T/4)^2.
  $$
  The three costs are bounded by $2p_{\rm low}$, $2p_{\rm act}$ and $2/T$. Each is at most $\varepsilon/3$ with the chosen parameters. Overlap between the positive atom and the negative terminal law is permitted by `NewtonTest`.
* [PatchPlane](StrictIsing/PatchPlane.lean) verifies the plane and six-site separation for transverse lattice mirrors. [Packet](StrictIsing/Packet.lean) proves that pushing signed weights to grid sites preserves sums and cannot increase total variation. It controls the rounded potential by variation times the kernel error. [Potential](StrictIsing/Potential.lean) passes from uniform potential cancellation to the required reflected double sum. Its alternative finite-net criterion is not needed for this particular construction.
* [Spheres](StrictIsing/Spheres.lean) assembles the estimates for any sequence of positive radii tending to infinity. The first finitely many terms can use a certificate at a larger radius, since the relevant requirements hold eventually. The positive weight is the root atom. The negative weight is the pushed terminal law. [Newton](StrictIsing/Newton.lean) then connects the test to the spin argument using the free-state inequalities proved in [the root module](StrictIsing.lean).
