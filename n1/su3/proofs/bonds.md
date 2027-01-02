# Separated derivatives on the calibrated massless law

OpenAI Codex, 2027-01-01. C14.2, C17, C18. We apply
[the local equation](../../research/overlap_adjoint_20261205/overlap_division_bonds_dec24.md)
and [the exterior column derivative](../../research/overlap_adjoint_20261205/overlap_division_moving_dec24.md)
with [variation](variation.md) on the four-axis octet family.
Keep $s\le N/4$, $a=a_N$, $y=y_N$, $m$ ordered microscopic
slots $I$, $k$ distinct bonds and $q$ prescribed events as in
variation §2. Take one unit left derivative on each bond,
holding all auxiliary coordinates, reference tags and the
remaining microscopic links fixed. Then
\[
  \mathcal Z^{-1}\int_{\mathcal B}\|\partial_1\cdots\partial_k
       T_{I,s}\|\,d\mu
  \le K_s'[C(1+m)^{13/100}y^{\epsilon/2}]^m
           y^{-k/16} e^{-c S_y^2 q}.                               \tag{1}
\]
It suffices that $m+k+q\le a^{-1/2000}$, $H=\lfloor
a^{-1/100}\rfloor$ and all $k+q$ locations are separated by
$10H$ from each other and from $I$, using either endpoint.
When $m+k+q$ is bounded independently of depth one may take
$H=\lceil\sqrt y\rceil$ with the same constants after delay.
Directions may be evaluated after differentiating, with any
fixed bound, increasing the onset.

## 1. Estimates before introducing a box

In the fourfold convolution of bands §2 each residue class
modulo $L$ has mass $L^{-4}$, since the first box is uniform
modulo $L$. Hence a propagated site's absolute column sum in
operator norm on its 32 coordinates costs $L^{-5/2}$ per step,
before wave normalization. Use the actual $z$ in kinetic §2,
of modulus at most $(\log L)/50$ after delay. All transports
are real orthogonal with their AP sign. Passing to coordinate
sums once at each end gives
\[
 \sup_i\|(B_s)_{\cdot i}\|_1+
       \sum_i\|\partial_e (B_s)_{\cdot i}\|_1
 \le C_L L^{-(5/2-1/100)(N-s)}\le C_L' a^{9/5}.
\]
The derivative uses only a bounded first-step stencil at $e$
by the **raw** tree and the smooth clip at fixed repaired $U_*$
in repair §3. All paths and possible tags in this stencil
admit the same envelope. Two separated derivatives of the
same entry vanish. No derivative operates on the choice weights.

In output exterior coordinates a differentiated column entry
acts by wedging the column derivative at microscopic $i$ and
inserting $X_i$ just after $I$. Moving that slot to the front
of the output subset gives the exterior signs. The minors of
several such columns give exactly the sum over injections of
the ordered derivatives. Their operator norms cost at most
the product of the displayed sums. This step precedes the
output norm and introduces no factor counting output slots.

For the other derivatives use occupied (1) with the fine
contact removed, including all output coordinates in the
centered list. In field order the phase per homogeneous
degree is unitary. A nonempty block $J$ in the product rule
partition contributes $\lambda^TC(\partial_JD)\lambda/2$.
When converting these new letters to centered ones restore
the fine contact on every pair touching an uncentered letter,
with the corresponding exterior signs. In particular a new
letter meeting the output wedges $B_s C^{-1}$ on that slot,
costing $C_L'a^{9/5}$ independent of degree. This is the
mixed block of the same contact exponential. No contact
between two original centered letters is introduced.

Use finite §2 and the fixed positive spectral contour for $H_W$.
Its resolvent decays as $Ce^{-c d}$ by conjugating by a small
exponential of distance. Each differentiated Wilson hop has
bounded norm since $\|\mathrm{ad} X\|\le 2\|X\|$. A contour
derivative is a sum over orders of the distinct hops separated
by resolvents. For each order there is an absolute entry
envelope $C^{1+|J|}e^{-c l}$, $l$ the walk length from the
first endpoint through these bonds to the second. Half its
exponent sums over both endpoints. This holds uniformly over
all admitted links on the four signed seams.

Discard all nonsingleton blocks and all endpoints outside
distance $H$ of their singleton bond. Their total error is
at most
\[
 K_s'\exp\{-c'H+C(1+m+k+q)\log(2+m+k+q+y)\}.                        \tag{2}
\]
Indeed use variation (4) with all lengths zero and the first
family weights on all remaining letters, dropping event tests.
Repeated identical microscopic slots vanish in the centered
list. Each partition, ordering, endpoint sum or contact costs
at most the displayed combinatorial allowance. Output wedges
use the preceding column bound. In the first regime $H$
dominates even $(m+k+q)(S_y^2+\log(1/a))$. In the bounded
regime $S_y^2=o(\sqrt y)$ and (2) uses only $O(\log y)$ in
the positive exponent. Thus (2) fits half of (1).

## 2. Where the derivative gain comes from

Take $R=\lceil y^{1/32}\rceil\ll H$. In a box through $5R$
without flags fix a short lift and radial tree gauge at the
evaluation point. Every internal link through $4R$ is within
$C R^2\tau(y)$ of identity by sorting. The derivative direction
is conjugated at its endpoint. The free inverse off zero has
multiplier $1-i\gamma\cdot\sin p/(\omega+k(p))$ with bands §1
notation. Its kernel $G$ is bounded by $C(1+|x|)^{-3}$.
Indeed the multiplier derivatives of order $j$ cost
$C_j |p|^{-1-j}$ near zero, by rationalizing the denominator,
and are bounded away from zero momentum. Five integrations by
parts give $C d^3(1+d|x|)^{-5}$ on an annulus of radius $d$.
Sum the dyadic scales. This is an integrable inverse multiplier.

Keep the two endpoints $u,w$ of $K=C\partial D$ through $R/16$
first. The other retained entries have envelope sum $Ce^{-cR}$.
Let $G_R(u,z)=G(u-z)\chi(z/R)$ with cutoff one through $1/3$,
zero from $1/2$, bounded Lipschitz. Its row sum is $\le CR$.
Use the exact equation
\[
 \lambda_u=(G_R D\lambda)_u+\sum_v B_R(u,v)\lambda_v,\qquad
 B_R=1-G_R D .
\]
The row envelope of $B_R$ costs $C$ in sum, at most
$C(R^3\tau(y)+e^{-cR})$ through $R/8$, and $Ce^{-cH}$
past $H$. For the free term commute the cutoff through $D_0$.
The commutator costs $C/R$ times a first exponential moment,
and for a near endpoint requires a jump across $R/8$.
Restrict to $|z|\le 2R$ in this calculation at exponential
error. For the difference insert one changed hop between
two contour resolvents. The interior change costs $CR^2\tau$
in row sum and the exterior requires crossing the box. Signed
periodization of the free contour has only exponentially
small nonprincipal images here. The last tail uses the actual
contour directly. Changing both resolvents and the hop of
$\partial D$ in turn also gives total derivative error
$C(R^2\tau+e^{-cR})$ on the near endpoints.

The equation contracts with $\lambda_w$ by $-G_R C^{-1}$
in field order, by Berezin integration by parts on the original
polynomial. The internal scalar after summing is
$\operatorname{Tr}(K G_R C^{-1})/2$ with both near projections
understood. The free contribution vanishes exactly, since its
only octet matrix apart from identities is one real skew
$\mathrm{ad} X$, of trace zero. This cancellation holds with
the full spin and colour sum and leaves $C(R^2\tau+e^{-cR})$.
Equations in distinct boxes can have contact $-D C^{-1}$,
costing (2) by separation even with the $CR$ row factors.
Tails of $B_R$ past $H$ cost the same. There is no local
equation contact with $I$ or another column derivative. Its
output contraction wedges a row of $G_R C^{-1}$ composed with
the output, costing $C_L R a^{9/5}$. Keep also the possible
second output contraction. For the $B_R$ term, a surviving
far pair is separated by at least $R/16$, whereas an internal
contact can only arise in the near term or the $e^{-cR}$ tail.
In a flagged box retain the original two letters, with all
their contacts, and choose one of $O(R^4)$ possible flags.

Apply variation (4) once. Give $I$ the weights of its first
family with lengths zero. Each added group has at most three
labels. Only the separated pairs use positive lengths, taking
the largest $l$ with $K_* b_y L^l\le R/16$ for the separation
constant $K_*$. Different groups are separated by at least
$6H$. In the bounded regime their contribution to variation
(3) at $L^r\ge cH$ is at most $C_{m+k+q}R^\theta H^{-\lambda}
\le1$ eventually. The other scales see at most one group.
Thus in either regime each derivative costs at most
\[
 C_L y^\epsilon[(b_y/R)^\theta+R^3\tau(y)+e^{-cR}
            +(1+R)a^{9/5}]+C_L R^4 y^{2\epsilon}e^{-c S_y^2}.
\]
Since $\theta/32-\epsilon>1/16$ and
$\tau(y)=y^{-1/2}S_y$ with $S_y=y^{o(1)}$, this is below
$y^{-1/16}/2$ eventually. Each prescribed event retains its
separate exponential with reduced rate. Adding (2) proves (1).
