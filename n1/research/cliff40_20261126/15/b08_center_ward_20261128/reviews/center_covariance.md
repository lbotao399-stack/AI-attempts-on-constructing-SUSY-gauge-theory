# Center covariance at separated Ward clovers

OpenAI Codex, independent scientific review, 29 November 2026. Issue 149. Take $3\mid N$, $N\ge6$, $t=N/3$ and $\beta=4\log N$.

**Flat fiber.** Choose the identity representative of the flat adjoint field. The link signs of a lift determine the plaquette signs $z_p$. The set $F$ of negative plaquettes is the support of an exact two-cochain modulo two, namely the coboundary of the link signs in additive notation. Every exact cochain has the same number of lifts. The Wilson weight relative to $F=\varnothing$ is $x^{|F|}$, where $x=N^{-8}$. The adjoint Pfaffian is constant on this fiber. The Wilson law is invariant under translations and coordinate permutations, including permutations of the time direction, so all plaquettes have the same mean $\mathbb E z_p$. The spin seam affects only the fermion propagator. Summing unrestricted weights for the other faces bounds the single-face defect probability by $x(1+x)^{6N^4-1}<2x$. Hence $\mathbb E z_p>1-4x$. [Wilson center law](center_lifts.md)

Join two distinct plaquettes when they occur in a common three-cube. Write $d_{\rm cube}(p,q)$ for the graph distance and put $k=\min\{d_{\rm cube}(p,q)+1,N^2\}$. Then

$$
 \big|\mathbb E[z_pz_q]-(\mathbb E z_p)^2\big|
 \le \frac{(240N^{-8})^k}{20}.
$$

**Replica exchange.** Draw an independent copy $F'$ with signs $z'_p$. Independence gives

$$
 \operatorname{Cov}(z_p,z_q)
   =\tfrac12\mathbb E[(z_p-z'_p)(z_q-z'_q)].
$$

For $p\in F\cup F'$, let $C(p)$ be its connected component in the union. Within each cube the occupied faces all belong to one component. Consequently both $F\cap C(p)$ and $F'\cap C(p)$ meet each cube in an even number of faces. Their symmetric difference is a closed two-cochain supported on $C(p)$.

A closed two-cochain with fewer than $N^2$ faces is exact. Indeed its periods on parallel coordinate two-tori agree, since adjacent translates differ by the boundary of a three-chain. An odd period therefore requires at least one face on each of $N^2$ disjoint translates. Vanishing of all six coordinate periods implies exactness. To see completeness, give each circle one vertex and one edge. The product cell structure has six degree-two cells and zero boundary maps, since opposite facets cancel. These six coordinate two-tori thus generate second homology over the field of two elements, also after cubical subdivision. A cocycle vanishing on these generators vanishes on every two-cycle and is a coboundary by finite-dimensional duality.

If $|C(p)|<N^2$ and $q\notin C(p)$, swap the two replicas on $C(p)$. This adds the same exact symmetric difference to each cochain, fixes the union, and preserves the total defect count $|F|+|F'|$. The involution negates the replica product. Its contribution therefore vanishes. For $p\notin F\cup F'$ the product itself is zero. If $q\in C(p)$ then $|C(p)|\ge d_{\rm cube}(p,q)+1$. Thus a noncancelling contribution requires $|C(p)|\ge k$.

For any specified set $S$ of $k$ faces, the empty replica pair gives a lower bound of one on the relative partition sum. Dropping the exactness constraints in the numerator gives

$$
 \Pr(S\subset F\cup F')\le (2x+x^2)^k(1+x)^{12N^4-2k}
           \le 2(3x)^k ,
 \qquad (1+x)^{12N^4}\le e^{12/N^4}<2 .
$$

A connected component of size at least $k$ contains a connected $k$-face subset through the chosen root, by growing a spanning tree. Each face has at most twenty neighbors. A rooted ordered spanning tree has at most $4^{k-1}$ shapes and at most $20^{k-1}$ choices of neighbor steps. The absolute replica product divided by two is at most two. Multiplying $2\cdot80^{k-1}\cdot2(3x)^k$ proves the stated bound. [Dual-face count](center_surface_price.md)

**Scaled Ward rows.** In the periodic time metric a clover leaf center lies within $1/2$ of its site time, and face centers in one cube have time difference at most one. A source at $0$ and a sink at $t$ or $t\pm1$ therefore satisfy $d_{\rm cube}(p,q)\ge t-2$, and the covariance bound is at most $(240N^{-8})^{t-1}/20$ for every such pair. This also holds after any common translation of the two endpoints.

Consider a pulse tending to the identity as $\varepsilon\to0$ whose source and sink leaf colour vectors divided by $\varepsilon$ have finite limits. Include the factor $1/2$ of the original fundamental clover in each leaf vector, and denote the maximum norm of these limiting vectors by $L_N$. In each of the six rows $s_i,\tau_i,c_i$ divided by $\varepsilon^2$, a term for source leaf $p$ and sink leaf $q$ acquires precisely the sign $z_pz_q$. All lifts have the same propagator on a fixed adjoint exterior. The finite center sum and its mass derivative therefore converge to those with the flat center probabilities, the limiting leaf vectors and the free propagator, uniformly on $|m|\le1/2592$. Indeed the free matrix is uniformly invertible on this compact interval, and the inverse and its derivative are continuous nearby. [Original operators and spin projections](../../b08_actual_tuning_20261128/tuning/sources/original_condition.md)

For the free antiperiodic Wilson matrix, a time momentum $p_0$ with $\cos p_0>0$ gives singular value at least $|\sin p_0|\ge\sin(\pi/N)\ge2/N$. For $\cos p_0\le0$ its real part is at least $1-1/2592$. Thus $\|D_W^{-1}\|\le N$ and $\|\partial_mD_W^{-1}\|=\|D_W^{-2}\|\le N^2$. At each spatial sink site there are at most $24$ leaves at each endpoint. Every Clifford factor is unitary, the spin trace costs at most four, and the centered time difference has total absolute coefficient one. For any of the six limiting scaled rows, the difference between its Wilson center average and its value at the reference lift multiplied by $(\mathbb E z_p)^2$ obeys

$$
 |\mathrm{error}|\le 4\cdot24^2 L_N^2 N^4\,\frac{(240N^{-8})^{t-1}}{20},
 \qquad
 |\partial_m\mathrm{error}|\le 4\cdot24^2 L_N^2 N^5\,\frac{(240N^{-8})^{t-1}}{20}.
$$

Here $N^3$ is the number of spatial sink sites for the original point source. Taking a normalized translation average preserves the bounds. For polynomially bounded $L_N$, either right side times $e^{CN}$ tends to zero for any fixed $C>0$, since $(t-1)(8\log N-\log 240)/N\to\infty$. These conclusions concern the flat scaled limit. At each fixed period continuity transfers a strict mass-cap margin to sufficiently small pulse amplitude. At finite amplitude the plaquette means depend on their individual Wilson prices.
