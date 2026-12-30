# Local charge and action in the corrected collar

Use the original four AP signs, the mass-one Hermitian Wilson kernel
and $\nu=-\operatorname{Tr}\operatorname{sign}H_W/2$ on equal even
tori. Fix a closed binary face field $B$. Denote the corrected
fundamental chord and deficit by
$$
 d_p=\|1-(-1)^{B_p}U_p\|,\qquad e_p=d_p^2/2 .
$$
Write $E=\sum_p e_p$ and
$E_R=\sum_{K\in R} E_K$ for unit four-cubes, with $E_K$ one quarter
of the sum of the 24 incident deficits. The original gauge support
has $d_p\le1/120$. The geometric estimates also work for auxiliary
arrays with $d_p\le 21/2500=0.0084$. No positive gauge density is
required on this enlargement.

The inputs at main 2132234d97c878a75827fbc268fe8642d228f42d are
A = n1/research/overlap_adjoint_20261205,
A09 = A/nonabelian_center_index.md, and
C = A/cubical_index_action.md. We retain C's cubical extension,
cell energy convention and fixed-smooth comparison. We sharpen
the interpolation estimates and allow binary flux.

## 1. A local action inequality

For any $0<\delta\le 21/2500$ choose the common smoothing below.
There are real cubical charges $q_K$ summing to $\nu/4$ such that
on every cube where the 24 corrected chords are at most $\delta$,
$$
        A(\delta)|q_K|\le E_K,\qquad
        A(\delta)=\frac{2\pi^2}{1+5\delta}.                           \tag{G1}
$$
On the other cubes use the global cap in the same bound. The
charges use only the individual cube's edges and $B$ there.
When comparing two fields take the same interpolation and smoothing.
If two such fields $U,V$ agree off a set $S$ of edges, take $R$ to
be the union of the cubes containing one of these edges. If the
joint chord bound on $R$ is $\delta$, then
$$
 \begin{aligned}
 E_R(U)+E_R(V)&\ge A(\delta)\,|\nu(U)-\nu(V)|/4 ,\\
 E(U)-E(V)&=E_R(U)-E_R(V)\\
          &\ge A(\delta)\,|\nu(U)-\nu(V)|/4-2E_R(V).
 \end{aligned}                                                       \tag{G2}
$$
Indeed the charges outside $R$ cancel. Every potentially changed
face occurs with all four of its incident cubes in $R$. On the
original collar $A(1/120)=48\pi^2/25$. Using C alone on the cover
in §3 already gives $9\pi^2/5$ on the original collar.

## 2. Interpolation constants

First use untwisted fundamental links. In C's construction take
$\xi$ smooth, constant near the endpoints, $\xi(0)=0$,
$\xi(1-u)=1-\xi(u)$ and $0\le\xi'\le1+\delta^2$.
Such a function is obtained by integrating a symmetric smooth
cutoff, normalized to have integral one. Use one axis order
everywhere. At any of the four extension stages let $d\le.009$
bound all pair magnitudes in one cube, as defined in C, with
$d\ge\delta$. Thus $d$ is an upper bound that may be increased
from one stage to the next. Let $s=\xi(u)$.
For $y\le d$, $2\arcsin(y/2)\le(1+d^2)y$ by the derivative bound.
Longitudinal magnitudes therefore gain at most $1+3d^2$.
For transverse pairs write $f_0,f_1$ for the endpoint magnitudes,
and $g_i$ for the four side magnitudes, repeating continuous
endpoints as in C. We claim
$$
 f(s)\le(1+2d^2)((1-s)f_0+sf_1)
              +1.24d\, s(1-s)\sum_{i=1}^4 g_i.                     \tag{G3}
$$

**Discrete face.** Its oriented holonomy $P(s)$ is a product of
four constant-speed geodesics. Identify $SU(2)$ with the unit
quaternions, whose Euclidean chord equals the fundamental operator
chord. Write $A=P'P^{-1}=\sum_i a_i$, conjugating each individual
left logarithmic velocity by its preceding factors. Then
$|a_i|\le (1+d^2)g_i$ and
$A'=\sum_{i<j}[a_i,a_j]$. The commutator is twice the cross product.
For any unit output direction, take oriented orthonormal coordinates
$x_i,y_i$ of $a_i$ in the perpendicular plane. That component of
$A'$ is $2x^T M y$, with $M_{ij}=\operatorname{sgn}(j-i)$.
Since $M$ has characteristic polynomial $t^4+6t^2+1$ and is
skew-symmetric, $\|M\|=1+\sqrt2$. Hence
$|A'|\le(1+\sqrt2)\sum_i |a_i|^2$.

The chord $f=|P-1|$ is at most $d+2(1+d^2)d$ by integrating
from the nearer endpoint. Off its zeros, the Hessian of the
Euclidean norm is nonnegative and $P''=A'P-|A|^2P$, so
$$
 f''\ge-|A'|-\tfrac12 f |A|^2
 \ge -(1+\sqrt2+2f)\sum_i |a_i|^2
 \ge -2.48d\sum_i g_i .
$$
Here $\langle P,P-1\rangle=f^2/2$. The same inequality in
distributions follows by replacing the norm by
$\sqrt{|P-1|^2+\epsilon^2}$ and taking the limit. Integrating
against the interval Dirichlet Green kernel gives (G3).

**Mixed face.** Use the exact formula of C's transverse estimates,
with $x=\|X\|\le(1+d^2)d$, $R_s=\operatorname{Ad}_{e^{sX}}$,
$J_s=\int_0^s R_v\,dv$ and $B_l,B_r$ the two transported
connection differences. Set $M_s=J_s J_1^{-1}$. Elimination
of the derivative of $X$ by the endpoint equation gives
$$
 C(s)=(R_s-M_s R_1)C(0)+M_s C(1)
           +(sI-M_s)B_l+(M_s R_1-sR_s)B_r .
$$
On the rotation axis this is linear interpolation. On the
perpendicular plane $R_s=e^{2isx}$ and
$M_s=e^{i(s-1)x}\sin(sx)/\sin x$, with the continuous value
at zero. The first coefficient has magnitude
$\sin((1-s)x)/\sin x$. Thus the first two coefficients are bounded
by $(1-s)(1+2d^2)$ and $s(1+2d^2)$, since
$x/\sin x\le1+2d^2$. The last two have equal norms. As in C,
$\|J_s-sJ_1\|\le x s(1-s)$ by comparing mean rotations on
$[0,s]$ and $[s,1]$. Multiplying by $\|J_1^{-1}\|\le1+2d^2$
proves (G3) from the two sides $\|B_l\|,\|B_r\|$ alone.

**Continuous face.** The quadratic commutator in the affine
connection interpolation costs at most
$2s(1-s)\|B_i\|\|B_j\|$, which also gives (G3).

**Accumulation.** Starting from $d_0=\delta$ in a cube satisfying
the local cap, or $d_0=.0084$ otherwise, take
$d_{i+1}=d_i(1+1.27d_i)$. This bounds both the longitudinal
update and (G3) since $2d_i\le .018$. All five bounds are
$\le1.05d_0<.009$, by $(1+1.27\cdot .009)^4<1.05$.
For C's cell norms $T,L$ of the transverse and longitudinal
arrays, respectively, the endpoint convex part costs $T$ by
Jensen and symmetry. The four-side sum costs $4L$ by squaring,
summing both endpoints in each orientation and counting the two
transverse partners, exactly as in C's cell-energy proof.
Also $|\xi(u)-u|\le\delta^2$, so
$\|\xi(1-\xi)\|_2\le1/\sqrt{30}+\delta^2<.184$. Therefore
$$
       T'\le a T+bL,\qquad L'\le a L,\quad
       a=1+3d_i^2,\quad b=.913 d_i .
$$
The squared operator norm is at most the larger Gram row sum
$a^2+ab+b^2\le1+d_i$ for $d_i\le.009$.
The four gains multiply to at most
$(1+1.05d_0)^4\le1+5d_0$. As in C, half the initial squared norm
is $E_K$, and half the final squared norm is
$\tfrac14\int_K-\mathrm{Tr}(F\wedge *F)$.
The self-dual decomposition gives (G1) for the signed integral
$\pm(8\pi^2)^{-1}\int_K\mathrm{Tr}(F\wedge F)$, choosing the
common sign to match $\nu/4$.

## 3. Identification and the binary lift

The final fundamental curvature has supremum below $.009$ in
each coordinate plane. Thus all intermediate represented
rectangles in C's exact-transport trisection have chord below
$1/50$ times their area. The copy perturbation is at most
$4/50$ against gap $\sqrt{1-30/50}$. C's sign trace comparison
and its cited fixed-smooth theorem apply unchanged. The flat
spin signs do not enter any rectangle. The proof only uses the
integer periods for discretization and successive trisection, so
it also works on the doubled side.

On the side-$2N$ cover, the pullback of $B$ is exact since
every period is multiplied by four. Choose a binary primitive
and multiply each pulled-back link by its edge sign. Corrected
faces become ordinary faces of exactly the same chord. The
adjoint shifts are unchanged by these edge signs. Use the
pulled-back AP signs. The 16 deck characters split the covered
operator into original operators with all possible additional
flat signs. They have the same index since interpolating the
added signs through unitary flat phases preserves the plaquette
bound and gap. Hence the covered index is $16\nu$. Averaging
the 16 lifted cell charges gives (G1) on the base. Sign choices
on a single cube differ by a vertex gauge because the cube
is contractible. The extension is equivariant under such changes.
This proves the locality and the common sign assertion.

The enlarged cap also obeys A09's congruence $\nu=2h\bmod4$.
To check the margin, start A09's four distinct successive
directional splits at represented bound $e\le .0168$.
The incoming maxima remain at most $5e/4\le .021$ since
$13e^2\le e/4$. A transverse gain per split is at most
$13e^2/4$ and a mixed factor is at most $17/50$, by the same
$2\arcsin(y/2)\le1.001y$ and second-derivative bounds.
The full round gives $(17/50)^2 e+13e^2/2\le e/4$.
The copy comparison has perturbation at most
$4\cdot1.001\cdot.021<\sqrt{1-30\cdot.021}$. The principal
lift signs on transverse faces cannot change branch along
these interpolations, and the mixed signs are pulled back as
in A09 §3. After four rounds the represented cap is below
$1/960$, so the corrected fundamental chords of the principal
faces are also below $1/960$. A09 on this refined field, with
the same spin interpolation argument, gives the claimed parity.
This comparison does not change any original integration variable.

## 4. Sparse sets and a geometric obstruction

Connect distinct edges if they belong to a common elementary
plaquette. Decompose the changed edges into components $S_i$.
Write $V^J$ for replacing in $V$ the links of components in $J$
by their values in $U$, and put $n_i=(\nu(V^{\{i\}})-\nu(V))/4$.
Every hybrid uses original faces from one endpoint or the other,
so $n_i$ is an integer by §3. In fact
$$
        \nu(V^J)-\nu(V)=4\sum_{i\in J} n_i .                        \tag{G4}
$$
Use the two-copy idea of A/sewn_zero_index_surface.md, with a
different rotation. On a pair of hybrids differing on $S_i$ and
possibly other components, conjugate the block-diagonal adjoint
edge matrices of $S_i$ by a common real copy rotation. Leave the
others unchanged. All other edges in a face meeting $S_i$ are
either also rotated or scalar in copy space. Each represented
plaquette is unchanged or conjugated. The AP signs are scalar
and the Wilson gap for unitary shifts holds throughout. A quarter
rotation exchanges precisely this component, preserving the sum
of the two indices by continuity. Taking one hybrid to be $V$
proves (G4) by induction. This works even if the incident
four-cubes of different components overlap.

The energy increment is additive too since no changed face
touches two components. Group the positive and zero increments
of index together and the negative ones separately. Summing (G2) for the two
groups relative to $V$ gives
$$
       E(U)-E(V)\ \ge\ A(\delta)\sum_i|n_i|-4E_R(V).                \tag{G5}
$$
If all nonzero increments have one sign, (G2) costs only
$2E_R(V)$. No count or likelihood of the neutral components
is estimated here.

A connected set of $m$ edges meets at most $4m+4$ four-cubes and
$5m+1$ plaquettes. The first edge meets eight cubes and six faces.
Each additional edge in tree order shares a face and the four
cubes incident to it with the previous union. The graph degree
is at most 18, so there are at most $4N^4 18^{2m-2}$ placements
by a depth-first tree walk from a positive edge. An arbitrary
set of $m$ edges has at most $8m$ incident cubes. Averaging its
regional energy over all translates gives $|R|E/N^4$ exactly.

For one component with $n_i\ne0$, write $R_i$ for its incident
cubes and $\eta=E_{R_i}(V)$. If both endpoints have cap $\delta$
there then each cell energy is at most $3\delta^2$ and each
affected face deficit is at most $\delta^2/2$. Applying (G2)
to the single switch gives
$$
  6\delta^2(4m+4)\ge A(\delta)|n_i|,\qquad
  \tfrac12\delta^2(5m+1)\ge A(\delta)|n_i|-2\eta .                   \tag{G6}
$$
On the original collar this requires at least **11,369 links**,
or at least **109,150** eventually for $\eta=o(1)$.
If both endpoints of every changed link in the component lie
in a graph ball of radius $b$ with $2b+4<N$, its cubes number
at most $16\binom{b+3}{4}$. In local coordinates the nearer
endpoint of the edge has distance at most $b-1$. For each incident
cube the four nonnegative nearest coordinate distances thus sum
to at most $b-1$, with two choices of side in each coordinate.
The bound $|R_i|\ge A(1/120)/(6(1/120)^2)$ requires $b\ge15$.
For $\eta=o(1)$ use $E_{R_i}(V^{\{i\}})\ge A(1/120)-\eta$
to get $b\ge18$. In particular if the joint cap tends to zero
a bounded number of links cannot suffice anywhere, even with
arbitrary spacing. For joint cap $O(N^{-2})$ a changing component
requires order $N^4$ links.

There is a stronger obstruction for changes in just one orientation
on a component. On the original collar the two endpoint Wilson
matrices have gap at least $1/\sqrt2$. Different indices give a
unit vector positive for one matrix and negative for the other
by intersecting the larger positive spectral space with the
opposite negative space. Hence the operator difference has norm
at least $\sqrt2$. For a single orientation this difference is
bounded by the maximum adjoint chord between corresponding links
because the two signed shift differences act on complementary directional
spin projectors. For an edge attaining at least $\sqrt2$, consider
the parallel links in its transverse three-torus at fixed
longitudinal coordinate. Every one at graph distance at most 47
must also change in the single switch.

Indeed otherwise take a shortest transverse path of length
$l\le47$ to an unchanged link. The side transports are the same
in both fields. Transport the parallel links back along the two
sides. Each successive fundamental distance in angle, after
correcting by the common face sign, is at most
$\theta=2\arcsin(1/240)$ in each field. Thus the first link
discrepancy in angle is at most $2l\theta<\pi/4$ by the triangle
inequality. Its adjoint chord is strictly below $\sqrt2$.
For $N>94$ the full transverse ball has
$\sum_{j=0}^3 2^j\binom3j\binom{47}j=142975$ edges.
This obstruction concerns the component's actual orientations
and uses no low-filling assumption.
