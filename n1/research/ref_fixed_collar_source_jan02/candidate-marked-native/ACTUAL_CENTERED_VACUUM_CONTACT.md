# Exact literal centered vacuum/contact and independent initial gauge concentration

Source head 986dd35e0c0c930b90b0cd5886fb066ff7126be0.
This packet uses the actual literal Paper finite
lattice law (not an assumed equality to a native
Markov law). It proves pointwise same-chirality
ordered pair/contact identities from the original
fiber/auxiliary source, exact literal gauge
symmetries of the vacuum and the exact common
same-chirality current contact, and a quantitative
gauge-only concentration on the **initial even-period
small-box schedule**. This gives a finite conditional
necessary symmetric-contact ratio for a genuine
physical row. It is not a proof of that row's
external Z, higher-loop/continuum Ward algebra,
or a score point; mixed fermionic bounds and
native corrected family identification remain
separate.

## 1. Original auxiliary ordered pair and pointwise centered contact

At a fixed gauge field let H be the actual
Gaussian matrix on the raw lambda variables in
Paper/Bilinear.fiber_bilinear, and C0=onSpin C.
The shear kernel in that proof replaces the
physical fiber variables by sigma=xi+lambda,
with independent auxiliary Gaussian −C0 and
raw Gaussian H. The local universal proof of
fiber_bilinear (its displayed intermediate
pair identity, from pair_average and
second_integral) gives, for any ordered
components p,q:

    fiber(sigma_p sigma_q) =
      kappa [ Berezin(gaussian(H) lambda_p lambda_q)
                         + C0(q,p) Berezin(gaussian(H)) ].

Here the nonzero scalar kappa is the original
auxiliary Gaussian integral; orientation is
the same on both terms. The displayed auxiliary
coefficient is C0(q,p), not C0(p,q):
Paper/Bilinear.gaussian_parts uses the original
right Grassmann derivative and pair_average
includes this precise sign. The independent
exact exterior checker reconstructs this
ordered two-block formula for all 16 ordered
pairs in the literal four-spin C example.

At a contributing actual lattice field suppose
fermion links are Regular and the actual
index is a multiple of four. These are the
precise Paper/Bilinear.bilinear_vanishes and
Paper/Invariance.original_chiral conditions.
Paper.Step11 supplies them for its stated
B, periods N=M*2*B and actual positive
cutoff support width. It applies fieldwise
on that support; no physical partition
lower is needed. Fiber rotation at theta=pi/2
has phase exp(i theta index)=1; a component
of chirality sign chi is multiplied by
i^chi. For a pair of the same chirality
the sigma bilinear changes sign, so its
fiber integral is zero pointwise. Thus

    Berezin(gaussian(H) lambda_p lambda_q)
        = −C0(q,p) Berezin(gaussian(H))

for every ordered **same-chirality** pair.
C0 includes same-site and same-color
Kronecker deltas. For different colors
or sites this contact is identically
zero. No division by a fermionic
Pfaffian at a zero mode has been made.

Summing CP_chi coefficients and using
the exact Paper/Bilinear.six
sum CP_chi C^T=−6 gives the raw chiral
bilinear equal to +6 times the vacuum
numerator, and the actual centered B_chi
integral zero. This agrees with the
exported bilinear_vanishes and Step11(3),
which in fact use the same pointwise
argument. Hence multiplication by any
gauge-only scalar before integration
preserves these identities, including
the actual plaquette scalar a0 used
below. They are not just an averaged
one-point assertion.

For separated target marks there is
also a direct auxiliary selection rule.
Auxiliary contact C0 is onsite in the
actual shear variables. A product with
distinct sites can have no xi
contraction between those sites. The
original ordered Wick integration thus
acts separately on each such site's
one target observable; surviving
auxiliary degree is even, so parity
and order are unchanged: physical
B_chi centered corresponds to sigma
chiral bilinear, and strength F lambda
to F sigma. If the other separated
marks have fixed total sigma chirality
multiple of four, one inserted chiral
B has additional charge ±2 and its
fiber expectation vanishes. For other
total charges this conclusion need not
hold. At overlapping sites the actual
ordered auxiliary Wick cross contractions
must be retained (no independent
normal ordering of each factor).
The arbitrary fermionic mixed receiver
is not replaced by this gauge-only or
separated charge statement.

## 2. Exact literal rooted rotation and AP seam bookkeeping

The raw gauge lattice site at x is
fineSite x=2x+1. A proper even pure
axis permutation P about that anchor,
or proper all-axis inversion P=−I,
acts on gauge-grid coordinates about
fineSite x and on fermion-grid
coordinates r(z)=x+P(z−x) modulo N.
These satisfy
fineSite(r(z))=fineSite x+
P(fineSite z−fineSite x) modulo 2N.
For a negative direction the rotated
raw stored link is the appropriate
inverse; the doubled fermion link
then inverts its two-link product
in reverse order at the shifted site.
For a positive permuted direction
both ordered steps permute without
a shift of the anchor. Probability
Haar on raw links is preserved by
permutation/inversion. The Wilson
weight including cutoff is unchanged:
each plaquette is mapped to a
conjugate plaquette (or inverse
depending on orientation) with the
corresponding permuted base point.
For SU(2) real trace is invariant
under inversion and conjugation,
so also the actual cutoff function
of that real trace. The full
oriented-plaquette product is
permuted exactly.

The fermion AP cut is handled
explicitly, not assumed invariant
at every reflected stored link.
For each original coordinate i use
the integer representative k_i(z)
in [cut_i+1,cut_i+N]. For a signed
rooted rotation put
m(z)=(k(x)+P(k(z)−k(x))−k(r(z)))/N
componentwise integer, and
eps(z)=(-1)^{sum_i m_i(z)}.
At x this sign equals one. For a
positive hop in i, k(z+e_i) changes
by e_i minus N e_i if z_i=cut_i.
The transformed unwrapped
coordinate changes by P e_i with
the corresponding integer-wrap
term. Compare it to k(r(z+e_i)).
Their m difference modulo 2 is
exactly the sum of the two cut
crossing indicators: original
positive crossing, and transformed
positive crossing (base r(z))
or reversed crossing (base
r(z)−e_j). Thus eps(z)eps(z+e_i)
is precisely the required ratio
of AP cut signs, including seam
and wrap. The exact signed
permutation R on site/color maps
each original hopping to the
correct permuted hopping, or
its adjoint for a reversed direction.
There is no unproved translation
by one fine gauge link of the
doubled determinant.

For P=−I the spin lift is
S=gammaFive, conjugating all
gamma_mu to −gamma_mu, commuting
with gammaFive, and preserving
C by S^T C S=C. For a pure even
axis permutation use pairs of
transpositions. For swap i,j set
v=(e_i−e_j)/sqrt2. Conjugation
by gamma(v) acts on gamma
vectors by (2 v v^T−I), the
negative of the transposition
reflection. Two such factors
therefore implement the product
of the two swaps exactly,
S=gamma(v)gamma(w).
Each gamma(v) is Hermitian unitary,
has determinant +1 and satisfies
gamma(v)^T C gamma(v)=−C;
their product has determinant
one, commutes with gammaFive
and preserves C. The checker
verifies all 36 such two-swap
products with the actual gamma/C
arrays, as well as the inversion
spin sign and the explicit AP
integer parity relations.

By Paper.Step02.wilson definition,
permuted/adjointed hopping terms
are matched by the spin conjugation:
symmetric hopping sum unchanged;
reversed antisymmetric hopping
difference has the sign reversed
by the corresponding gamma. Thus
the full Wilson, hermitian Wilson
and overlap at the rotated field
are similar by the actual
combined unitary site/spin relabel
U. Since U commutes gammaFive
and preserves charge as
U^T C0 U=C0, the Gaussian skew
matrix transforms by the
corresponding congruence
(U^-T H U^-1, with choice of
direction of the relabel). Its
determinant is one: site
permutation acts by blocks of
12 (even), AP site signs repeat
12 times (even), spin factors
have determinant one and
are repeated for each color/site.
Hence the original Berezin
integral and its raw polynomial
observables transform exactly
by the same linear substitution,
with no extra sign or division
by an orientation phase.

For the axial bilinear R_nu
of ACTUAL_STRENGTH_CONTACT_CHANNELS,
all-axis inversion has
S^T(C gamma_nu gammaFive)S
=−C gamma_nu gammaFive.
The anchor x is fixed and its
fermion sign squared is one.
Therefore the ORIGINAL LITERAL
unnormalized one-point axial
integral equals its negative,
hence zero. This needs no
partition lower and does not
imply zero with a non-invariant
external marker. No identification
with an arbitrary native retained
Markov family is inferred.

For the plaquette scalar a0_p(x)=
Re tr(P_p(x))/2, a proper **pure
even permutation** maps a forward
plaquette to another forward
plaquette at the SAME x,
possibly reversing its two
ordered directions, which leaves
trace unchanged. A4 acts
transitively on the six unordered
pairs. Therefore all six literal
one-point a0_p(x) numerators are
exactly equal, and their normalized
means equal whenever the denominator
is nonzero. This does not assert
that the raw forward onsite
24 field representation closes
under proper negative-axis
rotations: the earlier exact
clover counterexample stands.
Only these positive-axis
permutations preserve the raw
forward basepoint.

## 3. Exact same-chirality vacuum current contact and symmetric condition

Use the literal strength-current
contact of ACTUAL_STRENGTH_CONTACT_CHANNELS.
For the same chirality of variation
spin b and current output alpha,
the current's gamma triple and
the turnField gamma are each
odd under gammaFive, so the
two raw lambda spin indices s,t
in the gauge term have equal
chirality (opposite to output).
Hence §1 applies pointwise.
The epsilon term has a,b different
colors, so its ordered raw pair
contact is **exactly zero**
pointwise, even with the gauge F
coefficient. The beta F F
gluinoShift term connects
opposite chirality output/variation
indices (its total gamma
degree is odd and C commutes
gammaFive); it gives no same-
chirality component, whether
high, low or interacting.
Likewise the opposite-chirality
axial bilinear basis cannot
contribute to this same-chirality
gauge term. This is a statement
for the full literal contact,
not just the previously
computed high covariance.

Consequently the exact
same-chirality vacuum contact
on this literal regular,
index-divisible-four family
is the scalar chiral raw
B+6 term weighted separately
by each original a0_p. By §1
that bilinear numerator is
6 times the original vacuum
numerator at each field;
by §2 all six weighted
a0_p one-points are equal.
No weak-field approximation
is needed to combine them.
Write a_bar(x) for their
common literal mean when
normalized.

If the actual physical
effective row satisfies
RowsRead with scalar values
zz_chi,yy_chi on the
current-output chirality
chi (including source −i
time factor as in the
six-channel criterion),
the exact same-chirality
vacuum current variation
matrix on that block is

    6 a_bar(x) [
         (zz_chi+3 yy_chi) gamma_mu Gsum
                  +(2 zz_chi−6 yy_chi) I4 ] C P_chi,

where Gsum=sum_nu gamma_nu.
The raw chiral bilinear
partner is of the opposite
chirality, as in the
preceding current projection.
The row amplitudes are
constants of actual selected
mesh/coupling and multiply
current-output columns,
not differentiated gauge
functions. A physical
charge factor q multiplies
the entire matrix; any
time/Euclidean conversion
must be the actual one
of that row. For row
coefficients varying
within a chirality block
the full matrix formula
retains their individual
columns; the following
simple scalar ratio is
stated only in the
genuine common-row case.

On the same-chirality
block C is antisymmetric,
while (gamma_mu Gsum−I) C
is symmetric, since
gamma_rho gamma_sigma C
for distinct indices is
symmetric. Therefore the
full constant splits as

    6 a_bar [
       (zz_chi+3 yy_chi)(gamma_mu Gsum−I) C
        + (3 zz_chi−3 yy_chi) C ] P_chi.

The symmetric spinor-index
component relevant to a
same-chirality anticommutator
projection is the first
term alone. It is nonzero
as a matrix for a_bar
nonzero and zz_chi+3yy_chi
nonzero (e.g. direct
literal mu=3 on upper
spin block). Thus if an
actual physical Q Q
identification requires
this precise normalized
vacuum contact in that
channel to vanish without
another compensating
operator/contact term,
the conditional necessary
condition is q(zz_chi+
3 yy_chi) a_bar→0.
If the row remains
nonzero in amplitude
after physical charge
normalization, this
requires the relative
linear combination
zz_chi+3yy_chi to
vanish at that scale
or in its normalized
limit. In the exact
finite case yy_chi=
−zz_chi/3 makes the
constant purely
antisymmetric (24
a_bar zz_chi C P_chi),
not the full matrix
zero. This is different
from the earlier
no-nontrivial-full-
matrix-cancellation
statement. It does not
derive the physical
ratio y/z, since
actual effective row
Z, Q reconstruction
and other contact/
improvement channels
are not proved. The
external field smearing
and true site contact
normalizations from
ACTUAL_FINITE_RENORMALIZATION
are retained. No
physical algebra
contradiction or
anomaly follows solely
from this finite result.

## 4. Independent literal positive gauge-only concentration on the actual initial schedule

The common a_bar tends to
one along the initial
actual even-period
small-box schedule without
requiring an unresolved
native Markov receiver
equality. This uses
only the literal target
Wilson weight, actual
Paper.Step03 positivity,
and the finite free AP
operator estimate. It
is a gauge-only statement.

On the contributing
support of the actual
IsCutoff c, fermion
links Regular by Step03.
Let G(U)=
Berezin(gaussian(C0 D_U))/massIntegral
where D_U is the literal
massless overlap. By
Paper.Partition.gluino_berezin
and Paper.Positivity.gluino_nonneg
this is a nonnegative
real scalar. The actual
identity gluino_sq gives
G(U)^2=det D_U.
On the regular Wilson
band, sign H is unitary
and gammaFive unitary,
so D=(I+gammaFive sign H)/2
has operator norm≤1.
Thus 0≤G≤1 pointwise.
The common massIntegral
phase cancels in gauge-
only expectations, with
positive denominator by
Step03. No mixed fermion
numerator has been declared
positive.

There is a quantitative
free finite-size lower
singular bound. At trivial
gauge field the four
unitary AP hoppings
commute (Paper.Free).
A full cycle in direction
i crosses its cut once,
so each joint eigenvalue
z_i has z_i^N=−1.
For even N≥2 the absolute
imaginary part of such a
root is at least
sin(pi/N)≥2/N (distance
from 0 and pi both
at least pi/N).
Paper.ZeroMode.wilson_eigen
gives the free spin block
M + i sum_i Im(z_i) gamma_i,
M=−1+sum(1−Re z_i).
Its squared hermitian
Wilson eigenvalue is
r²=M²+sum Im(z_i)²,
with actual Step02 r≤13,
r>0. The overlap singular
value squared is
(1+M/r)/2 =
sum Im(z_i)²/[2r(r−M)];
here r−M>0 since the
sum is nonzero. Denominator
≤4r², hence singular
value≥1/(13N). This
holds on all joint
hopping eigenspaces
by simultaneous unitary
diagonalization, so is
a true finite free
singular bound. It is
not a physical mass gap
and it shrinks as N
grows.

Take the raw gauge
all-link ball of
fundamental chord
delta=β^(-1/2) (a
fixed smaller constant
is equally possible).
For sufficiently large
beta it lies within the
positive neighborhood of
identity of the same fixed
smooth cutoff c, since
each plaquette chord≤4delta.
Doubled fermion link
chord≤2delta by the
exact product bound.
Paper.Index.adjoint_near
sharp factor2 (or the
actual Paper.adjoint_near
lemma) gives adjoint
unitary perturbation
≤4delta. The shift
difference operator has
that norm bound because
it is a unitary
permutation times a
site-diagonal block
matrix with maximum
block norm bound.
In the actual Wilson
formula each of 4
directions contributes
at most twice this
shift difference (gamma
and gammaFive norm one).
Thus H(U)−H(1) has
operator norm≤32delta.

For both regular
fields the actual
Step02 uniform hermitian
band is H²≥I/2 and
||H||≤13. The native
convergent sign series
is H/16 sum_k c_k S^k
with S=I−H²/256,
c_k=binom(2k,k)/4^k,
0<c_k≤1, ||S||≤rho=511/512.
The difference satisfies

    ||sign H(U)−sign H(1)|| ≤
      (1/16)[(1−rho)^−1+
        (13*26/256)(1−rho)^−2] ||H(U)−H(1)||.

Indeed subtract the
two products and telescope
every S-power, with
||Delta S||≤26||Delta H||/256.
Thus the actual overlap
difference≤C delta
uniformly in N (factor
1/2 from overlap).
On the initial AdmittedSeries
the infrared_cost and
oneFlag explicit value
give log N=o(log beta),
hence beta/N²→infinity.
Eventually C delta≤1/(26N),
so the actual D(U)
singular values on this
small-link ball are
≥1/(26N). With actual
dimension 12N⁴ and G≥0,
G²=det D yields

    G(U) ≥ (26N)^(-6N⁴)

there. Only this small
gauge ball is used as
a denominator LOWER
bound; its gauge-orbit
probability need not
be dominant, as the
earlier strict-core
obstruction showed.

Let nface=6(2N)^4
and nlink=4(2N)^4.
The scaled literal
positive gauge weight
exp(-beta nface)
w(U)G(U) is exactly

    G(U) product_p c(P_p) exp(-beta s_p²/2),

since for an SU(2)
plaquette its fundamental
chord s satisfies a0=1−s²/2.
On this small ball all
s≤4delta, and c≥c_min>0
on the fixed continuity
neighborhood. Haar SU(2)
ball probability≥C0 delta³
by its unit-quaternion
polar density
(2/pi) sin² theta
and chord=2sin(theta/2).
Product Haar thus has
mass ≥(C0 delta³)^nlink.
The scaled actual
denominator therefore
has logarithm bounded
below by
−C N⁴(log beta+log N+1),
using beta delta²=1
and the displayed
Pf lower. All constants
are allowed to depend
on the original fixed
cutoff, not on N,beta.

On the event that some
raw face has chord≥t/2,
the scalar weight has
at least the penalty
beta t²/8 in its
exponential with no
other positive action
term. As G≤1, remaining
cutoff factors bounded
by c_max^nface and
Haar total mass one,
the normalized literal
positive gauge-only
probability of that
event is at most

    exp[−beta t²/8+
                    C N⁴(log beta+log N+1)].

For the actual initial
schedule
F0=beta t²=exp(2(loglog beta)²),
N⁴ log beta/F0→0,
log N=o(log beta),
this is ≤exp(−F0/16)
eventually. It is a
direct literal bound
with the same fixed
IsCutoff and actual
even periods, not a
borrowed native graph
denominator, no need
for the incomplete
literal/native scalar
startup equality.
For the common scalar
a_bar of §2,

    0 ≤ 1−a_bar
         ≤ t²/8 + 2 exp(−F0/16).

This establishes the
nonzero limiting scalar
contact factor a_bar→1
for the exact literal
same-chirality formula
above at this initial
scale. It proves no
mixed fermionic
observable estimate
and does not control
arbitrary deep stages
or select the actual
physical field Z.
