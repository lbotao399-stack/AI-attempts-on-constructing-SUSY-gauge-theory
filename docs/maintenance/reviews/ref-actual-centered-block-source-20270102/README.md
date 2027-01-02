# Literal centered Paper.blockGluino fluctuation gap and full undivided marked Gaussian step

A concrete bridge for the actual finite Paper.Step06 block map,
rather than identifying it with the different auxiliary average
in Paper.Step07. The existing Step07 gap proof does not itself
claim these two maps are identical; this packet proves the
additional centered form gap needed if that particular block
observable is to be used in a Gaussian source decomposition.
It is not a proof on the separate later native hard-two/soft
stationary RG map without its own operator binding.

Sources: #1639 head 886cfeabfa1d5407e5c06ebb1895c4e19ae4b608,
Paper.Transport.cellSite/cellTransport/blockGluino,
Paper.GluinoGap.gluinoLink/gluinoAverage/difference_bound/
overlap_real/gluinoForm/gluino_gap, Paper.Step02.hopping and
Paper.Bilinear auxiliary Gaussian convention.

## 1. Actual three-cell geometry and AP signs

Fine fermion side is 3N, raw gauge side 6N. For coarse x,
the 81 actual fermion sites y in its cell are

    y_i=3 x_i+1 + shift(d_i),  d_i in Fin 3,

with shift values 0,+1,-1 in the original order. These are
exactly the distinct offsets 0,1,2 from 3x_i; the cells are
disjoint and cover the entire fine torus, also N=1 (fine side
3). The center c has coordinates 3x_i+1. The physical raw
site used by the literal block is centerSite(fineSite x)
=2c+1, and its toCell(2,d) route takes two raw links per
nonzero coordinate step. In each signed direction this
is precisely the corresponding forward mid fermion link
from fermionLinks, or its exact inverse in reverse.
The original arrive_site supplies the true endpoint.
The path in the fermion lattice has at most four edges,
one per moved coordinate, and stays inside this cell.

Let B=Paper.blockGluino(U), the actual spin-color rectangular
matrix, with weights 1/9 (not 1/81). Write T_y for the
adjoint transporter along that exact unsigned path so its
spin extension maps the fine site's spin-color vector to
the cell center. Then

   (B psi)(x)=(1/9) sum_(y in cell x) T_y psi(y).

Every T_y is real orthogonal on color and identity on spin;
different cells have disjoint columns. The normalization
gives B B*=I on the coarse component space (81/9²=1),
B*=B^T and B commutes/intertwines all constant spin
matrices, including both chargeConj and realForm. This is
the literal Paper.blockGluino_spin, with real adjoint
and true distinct cell members. By contrast the Step07
corner gluinoAverage is a different matrix, with AP-signed
corner transports and 1/81 row weight. We do not substitute
one for the other.

Use the actual AP link sign of Paper.Step02.hopping:
e_i(z)=-1 iff z_i=cut_i, plus otherwise. The AP transport
on the center-to-y path is e_y T_y where e_y is the product
of the actual step seam signs. The negative step uses its
true positive predecessor sign. For each axis the center
to its three offsets has signs (1, e_i(c), e_i(c-unitStep i))
in the order (0,+1,-1). The latter two cannot BOTH be
negative: they are two distinct coordinate edges on the
fine torus of side 3N>=3. Thus their three-term sum is
either 3 or 1. The sign factors across the four axes,
since the AP sign in a direction depends only on that
coordinate; no coordinate-order dependence of the product.
Consequently

    S_x := sum_(y in cell x) e_y
         = product_(i=0)^3 (1+e_i(c)+e_i(c-unitStep i))
         in {1,3,9,27,81}.                                 (1)

This holds for ANY actual fixed cut, including cuts
inside a cell and the physical opposite cut. No need to
assume that the AP seam is moved out of the cell. In
particular this source cannot lose all its constant-mode
control by cancellation at a seam. The odd 3 per axis
is essential to this explicit argument.

## 2. Uniform actual centered-average Poincare estimate

For a fine spinor psi, let d_x be the sum of squared norms
of its AP covariant differences on the true INTERNAL
positive links of one cell:

   ||(e_i(z) Ad(V(z,i)) psi(z+unitStep i))-psi(z)||²,

V=fermionLinks(U). A negative traversal gives the same
norm as its positive predecessor difference by unitary
transport. Each of the actual center paths has length<=4,
so direct telescoping along it and Cauchy--Schwarz give

   ||e_y T_y psi(y)-psi(c)||² <= 4 d_x.

In particular this controls even a field with a large
flat holonomy or an AP sign across the cell. Split the
literal UNSIGNED B into

   B psi(x)=(S_x/9) psi(c) + E_x,
   E_x=(1/9) sum_y e_y [e_y T_y psi(y)-psi(c)].

The squared error satisfies
||E_x||² <= (81/9²) sum_y ||...||² <=324 d_x.
Using S_x>=1 and ||a+b||²<=2||a||²+2||b||²,

   ||psi(c)||² <= 162 ||B psi(x)||² +52488 d_x.
   sum_y ||psi(y)||² <=162 ||psi(c)||²+648 d_x
       <=26244 ||B psi(x)||² +8503704 d_x.

The cells partition the fine sites and their internal
positive edge sets are disjoint. Enlarge the latter
union to all physical mid links using nonnegativity.
For the actual squared Hilbert norm and signed hopping
T_i this yields the explicit uniform estimate, with C0=10^7,

   X:=||psi||²
      <= C0 [||B psi||² + sum_i ||(T_i-1)psi||²].           (2)

The constant is deliberately conservative. There is no
curvature hypothesis in (1),(2); in particular this is
a bound for the actual centered-path B, not its free
reference or a different gauge-cell average.

## 3. Actual uniformly accretive fluctuation form

Use the original Paper.GluinoGap.difference_bound exactly
as in its gluino_gap proof: if each mid adjoint plaquette
chord <=epsilon<=1/60, the original shiftNear bound,
plaq_regular and Step02.shift_is give

    sum_i ||(T_i-1)psi||² <=60 epsilon X
                                  +52 sqrt(D0) sqrt(X),
    D0=||D psi||², D=Paper.overlap cut V.

This uses the finite Wilson regulator's Safe margin,
not any physical massless D gap. The same original
overlap_real identity gives Re<psi,D psi>=D0 exactly
(the overlap is (1+unitary)/2). Choose the fixed
epsilon<=min(1/60,1/(240 C0)), achievable by shrinking
the one physical raw cutoff before the new fit: a mid
plaquette is a product of four transported raw fine
plaquettes, and adjoint chord is bounded by the sum
of their adjoint chords, uniformly in period. The
actual fixed trace cutoff is allowed smaller than
this and the earlier roof/index margins.

Use the same Young step as original gluino_gap:
52 C0 sqrt(D0 X) <=X/4+(52 C0)^2 D0.
Putting Q0=||B psi||² in (2), and 60 epsilon C0<=1/4,
yields

   Re<psi,(D+B*B)psi>=D0+Q0 >= c0 X,
   c0=1/[4(C0+(52 C0)^2)] >0.                              (3)

This is a true uniform lower bound for the actual auxiliary
FLUCTUATION form A=D+B*B with the literal Paper.Step06
centered transporter. It says nothing about a strictly
positive physical singular gap for D; the flat toron zero
modes of the preceding note are allowed and are controlled
here by B. The two different Step06/Step07 averaging maps
are therefore both legitimate possible fluctuation donors
in their own definitions, now with an explicit proof for
the centered one.

## 4. Locality of the actual fluctuation inverse and reconstruction

The original gluino_decay (Paper.GluinoForm) at b=1 gives
uniform exponential entry bounds for D+I, since
gluinoAverage(1)=I. Subtract the identity to get the same
type of bound for D. B*B is supported when both sites
lie in the same actual three-cell (distance<=2), and
has uniformly bounded entries because BB*=I. Hence
A=D+B*B has uniform exponential entry bounds. All
fermion matrix rows carry only 12 spin/color slots per
site. In the periodic sup-distance the number of sites
in a shell of integer radius r is at most (2r+1)^4;
this upper bound is uniform even when the shell wraps.

Fix any reference site o and W diagonal with weights
exp(alpha distance(o,x)), the same for all spin/color.
The matrix difference W A W^-1-A has weighted row and
column absolute sums <=C alpha for sufficiently small
alpha>0, by the triangle inequality for distance and
|exp(alpha t)-1| <= alpha |t| exp(alpha |t|), summed
against original exponential decay. This yields operator
norm <=C alpha by the Schur row/column bound.
From (3), ||A^-1||<=1/c0. Choose alpha so C alpha<c0/2,
then a Neumann inverse gives ||W A^-1 W^-1||<=2/c0.
Taking o at one source endpoint gives the uniform
entry bound

   |A^-1(x,s,a; y,t,b)| <= (2/c0) exp(-alpha distance(x,y)).

The genuine reconstruction L=A^-1 B* inherits exponential
decay from the coarse cell's center in the physical fine
distance, since B* has its actual finite complete cell
support. This is an all-row decay without any use of the
physical D inverse.

The original Paper.Kernel.controlled_of_gap can also be applied
LITERALLY to this centered donor, including its determinant
locality. Indeed B depends only on mid V=fermionLinks U:
the raw path traverses exact pairs of raw links starting
and ending on odd sites, so regard it as the rectangular
centered unsigned mid-path matrix for ANY V on side 3N.
This defines A(V) on the very same mid GaugeField type
required by Controlled, not a raw/mid read substitution.
For (B*B)_(p,q) to be nonzero both sites must be in that
same cube. Its two complete paths have all their actual
mid storage starts there, within distance<=2 of p.
Thus AgreeNear p R implies exact equality of this entry
for R>=2; for R<2 use the uniform bounded entries.
Combining this finite-range dependence with the actual
gluino_decay(1) dependence (subtract the identity) yields
the third local-difference hypothesis of controlled_of_gap,
as well as its ordinary entry decay. With (3), the original
theorem supplies the full Controlled S A c0 C' r, with
constants independent of N and fixed cut. In particular
there are bounded local terms w(V,x) satisfying
det A=exp(sum_x w(V,x)) with the original exponential
gauge-read locality estimate. The oriented Pfaffian of
C_f A is strictly positive by the accretive/realForm
homotopy, and its square equals det A after dividing by
Pf(C_f)^2. Therefore its exact normalized scalar factor is

  Pf(C_f A)/Pf(C_f) = exp(sum_x (Re w(V,x))/2).

Taking real parts and the factor 1/2 retains the uniform
local pressure estimate, without choosing arbitrary log
branches or assuming a physical gap. This adds the
actual centered fluctuation determinant locality as well
as its propagator.

## 5. Exact undivided full Gaussian step for this actual B

Take original raw lambda Gaussian with K=C_f D and
C_f=onSpin chargeConj (fine). Let C_c be the identical
spin form on the coarse cells. Since B is real and
intertwines C, B^T C_c B=C_f B*B. To get the strictly
accretive A above, introduce an AUXILIARY coarse Gaussian
eta with +C_c, NOT the physical sigma noise (which has
-C_f in Paper.Bilinear). This auxiliary operation is the
exact algebraic identity obtained by inserting

  [int dchi exp(1/2 (chi-B lambda)^T C_c (chi-B lambda))]
                                /Pf(C_c) = 1

in the raw lambda Gaussian. Translation of the coarse
Grassmann variables gives the constant numerator Pf C_c.
Use product exterior orientation with all fine modes
before coarse; both dimensions even. Expanding gives the
literal skew matrix on (lambda,chi)

   [ C_f A       -B^T C_c ]
   [ -C_c B       C_c    ].

Its fine block is invertible by (3), and the triangular
unit determinant change lambda=lambda'+L chi, with
L=A^-1 B*, gives the exact Schur factorization to

   diag(C_f A, C_c D_eff),
   D_eff=I_c-B A^-1 B*.

There is no D^-1. D_eff remains accretive: the original
non-skew block operator before C multiplication has real
form Re<lambda,D lambda>+||chi-B lambda||²>=0; choose
lambda=L chi so its upper component is zero to obtain
Re<chi,D_eff chi> >=0. Both C-transpose and realForm
symmetries are inherited by the same Schur operation;
no physical gap of D_eff is asserted.

Normalize each standard Pfaffian/Berezin functional by
the Pfaffian of its unit C. Let W_K denote normalized
Grassmann Gaussian average with specified antisymmetric
two-point covariance K, leaving all other letters in
their original order and retaining every partial
pairing/sign. The fine lambda' covariance is
-(C_f A)^-1=A^-1 C_f. For every finite raw ordered
polynomial F the exact identity is

  B_D(F)/Pf(C_f)
     = [Pf(C_f A)/Pf(C_f)] *
       [B_D_eff(W_(A^-1 C_f) F(lambda'+L chi))/Pf(C_c)].     (4)

Here W integrates only lambda' and leaves the chi
polynomial; the common nonzero Gaussian determinant
factor is the true fine-block weight. The notation
B_D_eff includes its own coarse top integration.
This proves the all-source algebra before gauge
integration, including singular vacuum/Schur matrices.

The physical target uses sigma=lambda+xi with independent
xi Gaussian of -C_f, whose normalized covariance is
-C_f (literal Paper.Bilinear.pair_average). Thus, for
a product of actual sigma words, the high fluctuation
covariance after the above change is A^-1 C_f-C_f,
since independent Gaussian covariances add. It remains
uniform exponentially local. For primitive sigma fields
at distinct fine supports, high contractions across
distant supports have the above exponential kernel
bound; all same-site contacts and exact ordering remain
in the Wick map. For original latticeField products,
use its actual -6 bilinear contact and the already
verified separated sigma dictionary, not an uncorrected
raw sigma product at collisions.

Finally the actual Step06 blocked sigma variable is
B sigma=B lambda+B xi. Its noise covariance is -C_c
since B real, BB*=I and BC_f B^T=C_c. The auxiliary
chi above has covariance +C_c around B lambda. Therefore
their exact relation for any coarse ordered polynomial O
is a local Wick correction W_(-2 C_c):

    physical sigma B-read of O
             = auxiliary chi-read of W_(-2 C_c) O.

Indeed W_K operators on Grassmann polynomials are finite
exponentials of the constant even contraction operator,
and compose by adding covariances; W_(+C_c) followed by
W_(-2 C_c) equals W_(-C_c). In a two-letter check this
subtracts exactly 2 C_c,pq from the auxiliary pair.
The correction is strictly onsite and spin/color local,
so no cross-site coarse contraction is fabricated.
It is essential for any local bilinear or contact.
This is an exact genuine single-step source dictionary
on the literal Paper.Step06 block, not a claim that the
auxiliary chi IS the physical B sigma.

## 6. Scope and audit

The positive local gap and source decomposition are fully
pointwise actual on the admissible smooth physical raw
cutoff, no statement requiring division by its massless
vacuum. Push the gauge field by the original blockGauge
and integrate its original conditional gauge measure to
obtain the corresponding exact one-step source of
Paper.Step06. This form need not coincide with the
separate native stationary hard-two/soft source,
whose true contextual row/projector and outer gauge
normalization still require their actual bindings.
After gauge integration and repeated steps the effective
fermion law is not generally a single Gaussian; do not
iterate the same free Schur formula on such an integrated
non-Gaussian state without proving its actual new
source expansion. No all-history mark convergence,
no normalized rare estimate for the full theory, no
native strict replay or construction grade.

verify.py checks the exact 3-offset AP sign sums for
small tori and every cut, actual normalized B row
orthogonality and cell Poincare bound in finite random
real orthogonal transport, plus exact rational
Pfaffian Schur and source orientation tests.
