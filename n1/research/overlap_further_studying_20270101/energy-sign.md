# A finite-period bound on the negative part of the flux energy

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the two prescriptions of
[Same vacuum](same-vacuum.md) and the numbers in
[Mixed normalization (1)](mixed-normalization.md).
We take the cutoff limit **before** every estimate of a
time derivative. Put
\[
 d=3^i,\quad V=(n_0d)^4,\qquad
 H=M-V^{-1}\log D_i^A,\quad e_i=-m_i/a_i .
\]
Take the common upper exponent $M$ of
[Magnetic denominators (1)](magnetic-denominators.md).
We work wherever $D_i^A>0$, at any real displacement in
$I=[0,R_x/8]$. We allow any fixed shift of the depth sequence,
with constants independent of that shift. The assertions
hold for each further limit defining the fields.

For $d$ sufficiently large we obtain
\[
   (m_i)^+ + (e_i)^-\le C e^{C H} d^{-1},
   \qquad
   |m_i|+a_i+a_i^{-1}+|e_i|\le C_\eta e^{\eta H}
                                  \quad(\eta>0).                   \tag{1}
\]
The second bound holds also for the smaller boxes. The
argument for the first bound uses the sign of a time
derivative on an interval of length $d/2$. It avoids both a
limit Hamiltonian and any pointwise scaling exponent at zero.
Compare the four-space cylinder estimate in
[Sign §§4–5](../overlap_adjoint_20261205/overlap_vacuum_energy_sign_dec25.md).
We will use a positive quadrature close to the singular plane.

## 1. Dependence on the vacuum denominator

Each individual cutoff estimate of $1/D_{i,N}^A$ can use
$\exp((H+1-M)V)$ beyond onset at this point. When stopping
at any fixed level $s$ the only new charge is $\exp(C_s V)$
by the absolute scalar increments. In the second prescription
the last comparison in Same vacuum (6) adds another such factor.
For this use choose the residue, initial level and plateaus
in Same vacuum §4 with the upper displacement endpoint
in all lower thresholds. The first level lies in a fixed
finite interval of possible residues. All comparisons there
are on auxiliary boxes or local, up to the final division.
One can make these choices simultaneously for the different
displacements, passing to a subsequence for the fields at a
particular displacement only. A prescribed subsequence already
converging on the original tests retains its limits. Thus the
constants of those comparisons are independent of the deficit.
At each fixed period positivity on separated tests after the
cutoff limit holds by [Reflection rate](reflection-rate.md)
and [Volume currents §4](volume-currents.md), irrespective of
the finite value of $H$.

We recall two consequences of the filled-cell argument.
In the second prescription any fixed number of bounded
reference tests on translates of unit boxes costs at most
$C\exp(CH)$ times the product of the seminorms of
[Fixed period §1](fixed-period.md). Indeed in Volume currents
(5) the change is a factor $e^{H V}$ on the whole torus.
For a cell of side $\ell$ its root gives $e^{H(n_0\ell)^4}$.
The averaging of scalar terms and products on sublists
use only finitely many such factors. This applies also to
the extended coordinates with lower fields on derivatives
of profiles as in [Short (3)–(4)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).
We keep the full spaces of readings in Fixed period §2.

The comparison matrix $U_i$ of the minimal **odd** fields
and its inverse obey
\[
                     \|U_i\|+\|U_i^{-1}\|\le C e^{C H}.             \tag{2}
\]
To check this dependence in Volume currents §4, retain the
factor $e^{CH}$ in (1) there. In (4) of Fixed period take
a matched resolution with
$A(1+H)\le\log M_{0,q}\le C A(1+H)$ in the increasing
prescription. Here and below $M_{l,q}=a_l/a_q^{\rm mesh}$
in mesh notation, with $a_l$ also a mesh length in this
expression. We reserve $a_i$ without a mesh designation
for the charge coefficient. Such a resolution lies inside
a plateau with the required margin. Indeed the number of
steps to skip at a joint is $O((1+\log\log x_q)^5)$ plus
the fixed ramp for the stage, and by the delay of
[Expansion (7)](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
the log spacing of admissible resolutions is $o(\log M_{0,q})$.
The original log resolution differs by a bounded constant.
For large fixed $A$ the first error is small at these
resolutions and the other three are uniformly small as
well. Thus the two rescaled reflected matrices have upper
and lower bounds independent of $H$. Both changes from
reference coordinates and their inverses cost at most a
fixed power of the resolution, by multiplying the one-step
bounds of Fixed period §§2,4 in the two prescriptions.
Congruence of the two measured matrices gives (2).

For the second inequality in (1) we need a smaller exponent
than (2). We use just the original charged bilinears,
$J,\bar J$ and their component fields. Every singleton
scalar vanishes at every step by the charge rule, including
the reflected components. Use
$\ell=3^{-h'}/2$ with integer $h'\ge0$, choose $s$ large
and fixed with $\ell$ a multiple of the level-$s$ spacing
and put the faces on level-$s$ link planes. Use only
the levels $l\ge s$ for the filled torus. They respect
the planes since the ratios are odd. The continuum tests
are translation covariant, hence reflection positive also
at these faces. There is no singleton scalar change in
moving a face.

For separated fixed test shapes in one such cell with
positive margins from its faces, the result of
Volume currents §§2–3 is
\[
                 |\omega_i(W)|\le C_\ell\exp(h_\ell H),
                       \qquad h_\ell=(n_0\ell)^4 .                  \tag{3}
\]
Here the test sizes and distances can depend on $\ell$.
At the lower end of the recursion the marked terminal
norms and absolute exponential cost $\exp(C_s V)$ and
the denominator costs at most $\exp((C_s+H)V)$, once.
One can also apply this directly to the two uncontracted
current labels in the definition of $m_i$, choosing $\int g=1$
and a fixed nonzero component of $t^\mu$. This proves (3)
for $|m_i|$.

## 2. A moving support inside the small cell

For the finitely many normalized two- and four-label tests
of Mixed normalization §3, let $q>s$ denote their original
resolution. First remove the formal exponential of **all**
within-cell scalars emitted at levels $l\ge s$. In field
order the resulting coefficient on any nonempty sublist is
a linear combination of separated subwords and the unit.
For a sublist of size greater than two this is in general
different from subtracting the scalar of that sublist alone.
The change commutes with reflection in the faces, since on
the levels used the complete emission maps are equivariant.
At fixed $d,q$ the scalar coefficients are bounded and one
can take their limits together with all the words.

In the filled product of these modified expressions, the
within-cell emissions now cancel. For a subset meeting $m$
cells use the weight
\[
  r^{|I|}L^{(29/10)m(q-\min(q,\max(l,l_0)))},\qquad l_0\ge s.
\]
Use the actual subset as $I$ here. The multiplication
inequality for the weights holds since cell counts are
subadditive. The one-cell bound of Volume currents (8)
continues to hold with $M_{q,l}=L^{l-q}$. For the larger
sublists this is exactly the joint estimate proved in
Mixed normalization §3, where the bound for **each**
nonempty sublist at $l<q$ has $L^{-29(q-l)/10}$. The
count of possible one-cell placements costs only the
spare cover times a constant depending on $\ell$.
Across cells, $l_0$ can be fixed in terms of $\ell$
alone. The radius change per excess cell costs at most
$L^{(58/10)(l+1)}$, absorbed by the exponential in
Volume currents (3). With $r=c_\ell P(q)^{-4}$ as there,
the quadratic contribution is at most $C_\ell r^2P(q)^3$.
Take $c_\ell$ small also for the finitely many levels
from $l_0$ to $s$. Cross-cell numbers are included before
support erasure. Thus the cost at level $s$ for a full
configuration, apart from the reciprocal weights, is
at most $\exp((C_\ell+H)V)$. The grid may be translated
to place the scaled tests well inside the designated cell.
They can be taken on the level-$q$ mesh with this margin.

Taking the root gives $C_\ell p_q L^{-29q/10}e^{h_\ell H}$
for a single modified nonempty sublist, with
$p_q=\exp(C(1+\log\log x_q)^3)$. To restore the
within-cell exponential, use scalar partitions with
one residual sublist, possibly empty. Each remaining
factor is a number bounded by $p_q$. Thus the error
from every nonempty residual uses (3) only once. For
the empty residual one can restore the levels $l<s$
in the scalar sums with error $C_\ell p_q L^{-29q/10}$
by the same total norm estimate. With the normalization
factors of Mixed normalization (5) this gives the following
bound for the errors of that finite set of comparisons
with the limiting separated tests:
\[
               \epsilon(q)+C_\ell L^{-2q} e^{h_\ell H},
                 \qquad \lim_{q\to\infty}\epsilon(q)=0.              \tag{4}
\]
Indeed the conversion at level $q$ uses only scale
polynomials, and the finite-window errors in Mixed
normalization §3 are local. In mesh approximations one
may use the smallest period as in Volume currents §4.

Take the least $q$ above a fixed threshold at which the
second term is smaller than a fixed small number, with
the first already below that number for all such $q$.
Then $L^{2q}\le C_\ell e^{h_\ell H}$. By the separated
divergence test and the invertible two-mass test in Mixed
normalization §3, at this resolution $|\sigma_q|\ge1/2$
and $c s_q\le a_i\le C s_q$ with uniform positive
constants. This uses the exact scalar equality $c_q=a_i1$
already proved at fixed period. The small number is chosen
using only the nonzero limiting divergence and the smallest
singular value of the limiting derivative matrix. The
current vector has unit reference norm, so the finite
products and inverse products of the fixed-ratio transfer
matrices bound $s_q$ and $1/s_q$ by $C L^{C q}$,
with $C$ independent of $\ell$. The powers of the mesh
and the scale factors in (5) there satisfy this bound too.
Consequently (3) and this estimate give the second
inequality of (1) upon taking $\ell$ sufficiently small.
No sign or nonzero lower bound on the finite-period
energy was used.

## 3. The current pair at positive separation

Here we need smoothness only on sets with a fixed lower
separation $\eta>0$, with **no prescribed dependence** on
$\eta$. In terms of the local lift of the translation difference
write
\[
  G_{\mu\nu;\alpha\dot\alpha}(x-y)=
         \omega_i(\bar J_{\mu\dot\alpha}(x)J_{\nu\alpha}(y)).
\]
The two current orderings are in the original conventions.
On any such set the kernel has
\[
         |\partial^\gamma G|\le C_{\eta,b}e^{C_{\eta,b}H}
                                      \quad(|\gamma|\le b).          \tag{5}
\]
On fixed small charts **including** coincidence it has a
distributional extension of order at most $30$, with bound
$Ce^{CH}$. For the latter use the two second-prescription fields
of (2) including their joint subtraction. In Fixed period §1
one has $m=10$, hence $2(m+4)+2=30$. To test the difference
profile multiply by a fixed unit-integral center profile and
use joint translation invariance. We use the extension only
on tests vanishing near coincidence, where all joint
subtractions drop out.

Here are details for (5), to separate this use of high fields
from any construction requiring a zero-energy state. Apply
[Separated regularity §§2–3](separated-regularity.md)
with both inputs of weight $7/2$, using (2) at the end.
The fields and the expansion output are odd. There are no
singleton constants. For the one-label estimate use local
boxes of radius less than $\min(\eta/1000,1/1000)$, with
a grid of spacing $1/2$ for the filled cells. Put each first
center at the same level-$q$ site $o$ by translation, shifting
the spectator as well. It is possible to keep the two boxes
in distinct cells with a fixed positive margin. In a coordinate
of separation below the cell spacing choose a face between the
two centers and avoid both residues near the faces. Above the
cell spacing one need only avoid the residues. Rounding $o$
costs at most the mesh. A spin transition in translating a
chart is constant on the lifted chart.

Write $\rho$ for a small test radius, $a$ for the mesh in
Expansion (7) with $\rho\le a\le\rho^{1-o(1)}$. For unit
bounded shape families $\phi,\psi$, the second of integral
one, write $\phi^{\rho,z}(x)=\rho^{-4}\phi((x-z)/\rho)$.
For either current component $A$ in the second reference,
and $W$ the other one smeared against $g$, we use
\[
 \left|\omega_i(A(\phi^{\rho,z})W)-
           \omega_i(O(D;\psi^{a,z})W)\right|
       \le C_{\eta,u}e^{C_{\eta,u}H}
                          \rho^{u-4}\|g\|_{C^j},\qquad
               |D|\le C_u\rho^{-2}.                                \tag{6}
\]
Here $u$ is any fixed half-integral odd-sector weight at
least $7/2$, and $j$ is fixed independently of $u$.
The same $D$ works throughout the first box.

For specificity, the following is the portion of the short
expansion used in (6).

* After changing the first insertion to level $q$ and removing
  $a^{-7/2-\epsilon}$ as an upper bound on its prefactor, one
  has an admissible single label of
  [Expansion (8)](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md).
  Indeed the minimal inverse column of Fixed period §2 costs
  at most $C_\epsilon M_{0,q}^{-1/2+\epsilon}$ before the
  profile volume, and the additional shape seminorms from
  $a/\rho$ are $\Xi_q^{O(1)}$. Use a fixed small $\epsilon$.
  With a single odd label the array is linear. There are no
  merged products. Reassign its root at $q$ to $o$, using
  spare cover for the old roots, and cancel the low readings
  through $u$ with the smooth profile $\psi$.
* More explicitly use the numerical projection of
  [Generation (5)–(9)](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md)
  and [the corrected single-label tuning, §1](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md).
  The zero-reading gain per child through $u$ is
  $C_j L^{-u-1}$ by [Physical step §6](physical-step.md)
  on the levels eligible for these readings. The inverse
  on the single-root lifts costs at most $L^{u+1/200}$,
  by triangular inversion on the compact readings and that
  gain on their complement. Thus the sum defining the
  corrected coordinate in Generation (7) converges with
  a remaining power $1-3/200$ when the complement is
  returned with exponent $u+1-1/100$. The moment test
  of Generation (9) on **one** smooth output at the
  earlier window of ratio $R$ gives a lower bound
  $P_q^{-C}R^{-u}$ on its coordinate map. Indeed for
  a unit vector and coordinate norm $b'$ its moments in
  weight $v\le u$ are bounded by
  $P_q^C(R^{v-u-1+1/100}+R^v b'+R^{-3}+R^{v-2u})$.
  The moment map is unipotent with bounded inverse by
  Generation (8). The bound follows since $R$ dominates
  every fixed power of $P_q$. Thus cancellation costs
  $\Xi_q^{O(1)}$ and the residual propagated to $l<q$
  costs $\Xi_q^{O(1)} M_{l,q}^{-u-1+1/100}$.
  This use of the corrected window involves only the
  coefficient of one external variable before pairing.
* For the filled copies of this residual use
  [Energy norm (8)–(12)](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md)
  at fixed margin. In this special case there is just
  one scale, one variable per cell and no partial clusters.
  Above $q$ its radius is $\Xi_q^{-C}M_{q,l}^{-C'}$
  with $C'$ larger than its growth degree. Below $q$
  the radius gains $M_{l,q}^{u+1-3/200}$ down to a
  fixed $l_0$. The spare $1/200$ and choice of the
  $\Xi_q$ power pay the step polynomials. The cost
  across $m$ cells of changing radii directly to the
  terminal ones is at most $M_{0,l+1}^{C''m}$ at
  level $l$, absorbed by the same cover as in Volume
  currents (3). Below $l_0$ decrease the constant in
  the radii finitely many times. Thus one filled root
  costs $C_\eta e^{C_\eta H}\Xi_q^C
  M_{0,q}^{-u-1+3/200}$. Reflection copies satisfy
  the same cancellation by covariance of the numerical
  projections on the common planes. The spectator cell
  uses just the fixed smooth bound of §1, so $j$ does
  not increase. In converting the output back to the
  reference, the inverse of its lift costs at most
  $C_\epsilon M_{0,q}^{4-7/2+\epsilon}$ by the forward
  matrices of Fixed period §2. The normalized profile
  contributes $a^4$. This proves both bounds in (6),
  absorbing subpowers of the mesh. Take a further limit
  of the finitely many coefficients for this one test,
  and then translate the physical expressions back.
  This proves the independence of $D$ from $z$.

For clarity, apply the Fourier argument of Separated
regularity §3 with $w$ the larger frequency modulus,
$\rho=1/w$ and desired decay $w^{-B}$. Choose $u>B+j+4$.
The input shape is a bump with sufficiently many vanishing
higher moments modulated at the unit frequency. Integrating
against the corresponding localized plane wave restores
that plane wave up to $O(w^{j-h})$ in $C^j$ for $h-1$
moments, so take $h>B+2j$. The output shape
$(1+(aw)^{-2}\Delta)^k\psi_0$ has integral one and bounded
seminorms since $aw\ge1$. Moving this differential operator
to the localized plane wave leaves at least one factor
$w^{-1}$ per power. For the two output seminorms of
order at most $j_u$ take $k>B+2j_u+2$. This gives the
desired decay with constant $C_{\eta,B}e^{C_{\eta,B}H}$.
Take $B>b+8$ and invert. This proves (5). Neither spatial
energy bounds nor a rotation group beyond the lattice
symmetries was used.

## 4. Convexity on the spin circle

Take time to be axis four. Contract the current pair as
\[
       g_\mu(t,z)=\sum_{\alpha\dot\alpha}
         (C\gamma_4)_{\alpha\dot\alpha}
                    G_{\mu4;\alpha\dot\alpha}(t,z).
\]
Here $C$ inside the spin matrix is charge conjugation.
Off zero it is a conserved vector by
[Separated currents (1)](separated-currents.md).
Full inversion gives $g_\mu(-t,-z)=-g_\mu(t,z)$, since
the two vector signs cancel and the spinors have opposite
chirality. The outward flux on a small enclosing surface
is $-2m_i$. Indeed the derivative of a cutoff equal to
one near the source tests the negative outward flux,
and the spin contraction of $t^4$ is two in
[Charges §1](../overlap_adjoint_20261205/overlap_physical_charges_dec25.md).
One may first use an inner smooth unit bump and let it
approach a point, by (5) on the outer shell.

Take a real smooth $\phi$ supported inside the spatial
unit ball with $\int\phi^2=1$, $\chi=\phi*\phi(-\,\cdot)$,
$\chi_R(z)=\chi(z/R)$ and $1\le R\le d/8$. Set
\[
              A_R(t)=\int\chi_R(z) g_4(t,z)\,dz,\qquad 0<t<d .
\]
Use the local lift in space. For $0<t_j<d$ the matrix
$A_R((t_j+t_k)/2)$ is positive semidefinite. To see this
insert the components of $J_4$ at times $t_j/2$ with
profile $R^{-3/2}\phi(\cdot/R)$ and take the sum of
their reflected forms. Reflection gives $-C\gamma_4$
on this time component as in Sign, Lemma 3. Inverting
the difference and exchanging the spatial variables
cancels this minus sign. Sharp times follow by smooth
approximation at fixed positive separation. Thus $A_R$
is real nonnegative and midpoint convex by the two by
two minor and the arithmetic-geometric mean inequality.
Continuity gives convexity. **Antiperiodicity** in time
and inversion give $A_R(d-t)=A_R(t)$, so
\[
            h(t)=\int\sum_{j=1}^3 g_j(t,z)\partial_j\chi_R(z)\,dz
                  = A_R'(t)\le0\qquad(0<t<d/2).                    \tag{7}
\]
The equality uses conservation and compact spatial support.
The spin sign in this argument is that of A. We never
use reflection positivity for the magnetic twist.

## 5. Side flux with a positive time weight

Split the spatial integral defining $h$ into near and
far parts $h_0,h_1$ with a smooth spatial cutoff $\zeta$
equal to one on the unit ball and zero outside radius two.
Here $\zeta$ multiplies the integrand, after the derivative
of $\chi_R$. Both parts are even in time by inversion and
the even choice of $\zeta$. On the slab $|t|\le1$, (5)
gives
\[
              \|h_1\|_{C^{128}}\le C e^{C H}R^2 .                  \tag{8}
\]
The factor $R^2$ comes from the first derivative and
the support volume. The near part may be singular at
zero. For any smooth test $v$ supported in $(-1,1)$
and vanishing near zero we have
\[
       \left|\int v(t)h_0(t)\,dt\right|
               \le C e^{C H} R^{-2}\|v\|_{C^{30}}.                \tag{9}
\]
Indeed $\zeta\,\partial_j\chi_R$ has this $R^{-2}$
bound through order 30 by $\nabla\chi(0)=0$. Apply
the distributional bound of §3 on finitely many charts.

For any integer $p\ge1$ there is a smooth **nonnegative**
$b$ on $[0,\infty)$, zero near zero and one beyond one,
with
\[
       \int_0^1 t^j(1-b(t))\,dt=0,\qquad 0\le j<p.                \tag{10}
\]
Start with one minus a smooth cutoff supported in
$[0,\lambda)$ equal to one near zero and between zero
and one. On a fixed interval inside $(1/2,1)$ add
a smooth nonnegative bump times a polynomial through
degree $p-1$. The moment matrix there is positive
definite since the bump is positive on an interval.
The coefficients are $O_p(\lambda)$ because the
lost moments are. Thus for small enough $\lambda$
the corrected weight stays positive on that interval.

Take $p=128$, $\tau=R^{-1/32}$ and initially $R$ large
enough that $\tau<1/2$. By (8), Taylor expansion at zero
through degree 127 and (10),
\[
 \left|\int_0^1(1-b(t/\tau))h_1(t)\,dt\right|
                         \le C e^{CH}R^2\tau^{129}.
\]
By (7) the real part of the integral of $b(t/\tau)h_1(t)$
is bounded above by the absolute value of the integral
of $b(t/\tau)h_0(t)$. For the latter use a smooth time
cutoff equal to one up to $1/2$ and supported below
$3/4$. On its support use (9) extended by zero at
negative times, and on the rest use (5). We conclude
\[
       \Re\int_0^1 h_1(t)\,dt
          \le C e^{CH}\left(R^{-2}\tau^{-30}
                             + R^2\tau^{129}\right)
          \le C e^{CH} R^{-1}.                                     \tag{11}
\]
Only the far part was Taylor expanded. A signed test
in (7) would invalidate this estimate.

Apply the divergence theorem to $\chi_R g$ in the slab
$|t|\le 1$ with the cylinder $|t|\le1/2,\ |z|\le1/2$
removed. The two caps sum to $2A_R(1)$. The outward
flux of the removed cylinder is $-2m_i+O(e^{CH}R^{-2})$
since $\chi_R=1+O(R^{-2})$ there. Its complement in
the slab contains the entire far part, and the remaining
near integral on that complement is $O(e^{CH}R^{-2})$
by (5). Hence
\[
         0\le A_R(t)\le -\Re m_i+C e^{CH}R^{-1}
                       \qquad (1\le t\le d/2).                    \tag{12}
\]
Bounded $R$ follows by (5) and (3). Taking $R=d/8$
proves the first part of (1) with §2. For the real
displacements with $r_i>0$ reality of $m_i$ already
follows from Mixed normalization (1). At any exceptional
point the sign bound means the bound on the real part.
The second estimate of (1) is a modulus estimate everywhere
that $D_i^A>0$. The estimates do not say the flux energy
has a definite sign at fixed period.
