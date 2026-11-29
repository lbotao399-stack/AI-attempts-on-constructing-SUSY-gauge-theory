# Exact local updates of the Wilson–Majorana sea

Issue 149, cliff40-15, Wilson–Majorana B08.3. Human operator Li Botao. OpenAI Codex, calculation and implementation. Input `a9fb999926bace9ea50329e0d1c2a5e93974c366`. At fixed positive bare mass in the original cap, an entire ordered Gibbs sweep for the gauge law including one adjoint Majorana field costs expected $O_m(N^4)$ real-arithmetic operations. At a small negative running mass, one sweep of its absolute law at stationarity costs $N^4$ times a power of $\log N$. In both statements each accepted replacement has the exact one-bond conditional distribution. Readouts use the oriented sea sign at a sign-changing mass.

### Deciding a bond update from its neighborhood

At the incoming field suppose $\operatorname{Re}D_m\ge hI$, with $h>0$. In the [one-link formula](conditional_review.md) only the twelve columns on the two bond endpoints enter the vacuum ratio. The change of the two directed hops has rank at most eight and norm at most two for every replacement. The physical seam contributes its original common minus sign. Put $M=8+1/2592$ and $r=(M-h)/(M+h)$. Substitute the [degree-$J$ polynomial inverse](local_sea.md) for $D_m^{-1}$. The twelve columns then propagate at most $2J-1$ bonds. Starting from their point supports, successive local stencil evaluations cost $O(J(1+J)^4)$ operations including initialization of the local buffers.

Write $p(q)$ for the oriented Pfaffian at replacement $q$ divided by its incoming value. The truncated result $p_J(q)$ satisfies, uniformly on the entire quaternion sphere,

$$
 |p(q)-p_J(q)|\le \frac{16}{h}(1+4/h)^3 r^J .
$$

For the calculation put the skew update into at most four paired singular blocks with amplitudes at most two. The ratio is a sum over subsets of those blocks of the corresponding compressed inverse Pfaffians, weighted by signed products of their amplitudes. A minor of size $2k$ changes by at most $kL^{k-1}$ times the inverse error when both inverse covariances have norm at most $L$. The inverse error is at most $2r^J/h$ and one can take $L=2/h$. Summing $\binom4k k2^k L^{k-1}$ gives $8(1+2L)^3$. This reasoning uses the oriented quartic polynomial even when the proposed field is singular. [Signed expansion and independent proof](../reviews/local_metropolis.md)

For a pure Wilson conditional proposal, compare one fixed independent uniform to $\min(1,|p(q)|)$. Refine $J$ until the enclosed probability lies to one side. At degree $J$ the unresolved part of the unit interval has length at most twice the displayed error. The same decision gives the sign of every accepted ratio because a strictly positive lower bound for its absolute value excludes zero from the ratio interval. This construction implements the exact Metropolis step.

### Drawing the entire conditional distribution

For a direct Gibbs draw at $m>0$, each replacement and the reverse replacement satisfy the same bound $h=m$. The nonidentity part of the determinant has at most eight singular-value factors in the compressed perturbation determinant bound: equivalently integrate over the rank-eight update subspace. The determinant bound and its reverse give

$$
 (1+2/h)^{-4}\le p(q)\le(1+2/h)^4 .
$$

Thus proposing from the pure Wilson one-link law and accepting with probability $p(q)/(1+2/h)^4$ gives its exact Majorana conditional, with mean acceptance at least $(1+2/h)^{-8}$. A fresh proposal uses a fresh uniform. The preceding local evaluations resolve each comparison in finite expected work independent of $N$ and of the staple concentration. An ordered sweep consists of $4N^4$ such conditional draws.

For a good negative-mass starting field the proposed spatial link can change its gap. Instead propose from the Wilson staple at half its concentration, $z/2$, where $z=\beta|\mathrm{staple}|$. The Pfaffian has spherical degree at most four. In stereographic coordinates about the staple direction, scaled by $\sqrt{1+z}$, the [polynomial coefficient envelope](../reviews/bond_sampling.md) bounds the remaining target density $|p(q)|e^{-z(1-w)/2}$. Here $w$ is the real quaternion component in the staple frame. The coefficient norm of the rescaled polynomial of degree at most eight is at least $(1+z)^{-4}$, since $p=1$ at the anchor. Fixed-grid interpolation with the local inverse computes an upper envelope within a fixed multiplicative factor of the bound in the review once the coefficient errors are below $(1+z)^{-4}/4$. Use this upper envelope for every trial at that exterior and resolve the remaining acceptance comparison by doubling $J$. The accepted relative density is exactly $|p(q)|e^{zw}$. Its normalized law at fixed exterior is independent of the anchor. The expected number of trials is bounded solely in terms of degree four. Incoming fields with identical exterior can require different amounts of computation.

The coefficient bound and the probability of an unresolved comparison give expected work per good update of order

$$
 \big[h^{-1}\log((2+1/h)(2+z))\big]^5
$$

for $0<h\le1$. Indeed $r^J\le e^{-2hJ/M}$, and the deterministic work increases by at most a fixed factor at each doubling while the remaining error decays as $e^{-c hJ}$. The work of a trial can depend on its success. Independence of fresh trials from earlier failures still gives total expected work equal to the mean work per trial divided by its success probability. [Envelope, interpolation and retry proof](../reviews/bond_sampling.md)

### Equilibrium cost at negative running mass

Use the [spatial box test](temporal_marginal.md) with exceptional probability at most $N^{-12}$ in the stationary absolute sea law. It applies on both logarithmic stiffness schedules in that theorem. Store the sums of its local plaquette tests and the count of bad boxes. A spatial replacement changes at most three roots in the forward spatial plaquettes. A temporal replacement leaves all these tests fixed. Computing each clipped least eigenvalue to the required *lower* accuracy uses bisection with the seven principal minors of a real three-dimensional Gram matrix. The finite tolerance and the corresponding probability bound are proved in the [independent cost review](../reviews/local_metropolis.md).

On a bad incoming field evaluate the nonsingular anchor inverse with $O(N^{12})$ operations and draw the conditional using the finite polynomial. The singular anchor set has zero absolute equilibrium probability. Every bond substep preserves the same stationary law. With $V=N^4$, the expected total cost from the bad substeps is $O(V^4N^{-12})=O(V)$, including spatial moves that take a good field into a bad one. The sign can be initialized with one direct Pfaffian if it is needed and subsequently propagated by accepted ratios. The initial equilibrium field is a hypothesis of this cost bound.

On the full shrinking interval of the temporal marginal theorem, $h\ge c(\log N)^{-7/6}$ and $z\le6\beta$. This yields expected sweep cost $O(V(\log N)^{35/6}(\log\log N)^5)$. On its fixed-strict-margin interval $-b/\beta\le m\le0$ the exponent $35/6$ becomes $5$. At the positive endpoint the $O_m(V)$ result is valid from any starting field. These are operation counts for exact arithmetic and random draws. The fallbacks at the running negative mass cover the full gauge space under the stationary law.

A stationary fine-field draw followed by the normalized October history has the prescribed coarse gauge law. Evaluate the signed source and the conditional coarse mark on the same fine field. The [recovered marked-push identity](OctoberSeaError.lean) controls incoming integrated errors. Estimating the physical mass from finite runs still requires control of initialization, the integrated signed Ward signal and its denominator.
