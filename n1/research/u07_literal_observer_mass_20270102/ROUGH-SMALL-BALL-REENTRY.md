# Physical rough small-ball estimate on the literal half-overlap

This revalidates the deterministic analytic small-ball source used
in MovingObserver Concentration §2 on the actual original all-four
AP native operator, using the literal local overlap/kernel
identification in NATIVE-LOCAL-KINETIC.md. It retains the genuine
cubical smooth-index comparison and small-curvature Coulomb gauge
theorems indicated by original Extension as mathematical donors;
it is not a native strict reconstruction of those theorems.
No selected probability history, physical mass gap, or grade is
deduced from the present deterministic argument.

## 1. Actual stronger face-local chiral form

The crude local comparison in NATIVE-LOCAL-KINETIC identifies
the exact physical D=(1+H0 S^-1)/2, S=|H0|, the unitary all-AP
shift and the actual supported plaquette cap d_p=||1-Ad U_p||
<=epsilon=1/60. To use original rough concentration it is
important to retain the substantially sharper chiral inequality
of Faces(1), not replace it by a global W maximum. Write
L_i=1-(T_i+T_i*)/2, delta_i=(T_i-T_i*)/2, A=Σ gamma_i delta_i,
H0=L-1+A, L=Σ L_i. Exact multiplication gives

    S²=1+Q-F+C,
    Q=Σ_{i<j}{L_i,L_j},
    F=Σ_{i<j} gamma_i gamma_j [delta_i,delta_j],
    C=[L,A].

For a positive face in the ij plane order corners cyclically.
In a frame chosen on that face alone, each cyclic adjoint
transport is R=Ad exp(i theta n·sigma/4), with R^4=Ad U_p.
The four AP spin seam signs have product one, so this exact
local gauge choice includes their flat endpoint changes; no
physical spin sign is dropped from a noncontractible path.
Put J=R²-R^-², ||J||=2 sin theta=d_p. In color and spin
counting norms the true face summands at corner a are:

    Q_p w = w_a/2 - (R w_(a+1)+R^-1 w_(a-1))/2
                   + (R²+R^-²) w_(a+2)/4,
    F_p w = gamma_i gamma_j J w_(a+2)/4,
    C_p w = (t gamma_i-s gamma_j) J w_(a+2)/4.

Here s,t are the signs of the two steps into this face along
i,j from corner a. Check their actual orientation: the i-then-j
path minus j-then-i path is st J. Its coefficient in F is
st gamma_i gamma_j/4, and in C is
(s gamma_i-t gamma_j)/4, giving the displayed factors.
Q follows from expansion of the two L products: each corner
receives 1/2 from each of four faces in the plane, each edge
term is shared by its two faces, and each opposite-corner
two-step term is counted once. Different face frames may be
used in this deterministic form sum and are returned to the
actual original site frame before summation.

Let Q have negative part bounded above by P=Σ_p (Q_p)_-,
the sum of the per-face magnitudes, not a global negative
part replacement. On the exact four-cycle color eigenphase
z=0,±theta/2 of R and angular mode kπ/2 write c=cos(kπ/2+z).
Then Q_p eigenvalue is c²-c, the edge form eigenvalue is
2(1-c). Put b=sin(theta/2)<=1/240, ell=cos(theta/2)>=.9999,
so d_p=4b ell. At k=0 the possible loss is
ell(1-ell)<=b²/(1+ell)<=.0315 d_p².
At k=2 there is no loss. At k=1,3 the ratio of the
loss to edge eigenvalue is max(c,0)/2<=.0021.
Every loss is <=1/240. Each positive edge belongs
to six faces and each site to 24 face incidences.
With e²=Σ_i ||(T_i-1)w||² and
B(x)=1/4 Σ_(p incident x) d_p², these exact counts imply

    ||P||<=.1,   <w,Pw> <= .0126 e² + .126 B_w,
    B_w = Σ_x B(x)||w(x)||².

For the F term replace its opposite-corner entry by a
same-corner entry with the same Hermitian spin-color
coefficient gamma_i gamma_j J. The difference form is
-1/8 Σ_a <w_a-w_(a+2), gamma_i gamma_j J(w_a-w_(a+2))>.
Only the odd angular modes occur; their ratio of the
absolute loss to edge energy is <=d_p/[4(1-b)].
After the six-face edge count,
|<w,(F-Fbar)w>|<=.0252 e². Its actual same-site coefficient
Fbar has the oriented averaged based curvature
G_ij(x)=1/4 Σ_four incident ij faces 2 sin theta_p n_(p,x),
using the original actual based loop and orientation at x.
No gauge-dependent face axes are compared without returning
each to the actual site frame.

For the remaining joint estimate use the 24 actual
opposite-corner inputs J w_(a+2) at a site, norm weighted
by 1/4. By the actual opposite-corner permutation the
sum of their squared norms is <=B_w. Row maps M,N
with coefficients gamma_i gamma_j and
t gamma_i-s gamma_j, each with weight 1/4, have

    M M*=6 I, N N*=12 I, M N*=0,

by the actual Clifford relations, the four independent
quadrant signs and their zero sums. It follows that the
stacked row (sqrt(2) M,N) has squared norm 12 and
M-N has squared norm 18. Thus

    2||F w||²+||C w||²<=12 B_w,
    ||(F-C)w||²<=18 B_w.

This joint estimate is necessary: adding independent
row upper bounds would lose the energy margin below.
Let Y=P+F-C. With B<=6 epsilon²,

    ||Y||<=.1+sqrt(108) epsilon<.274.

For a chiral w, P,F preserve chirality while C reverses it,
so orthogonality gives
||Yw||²<=2||Pw||²+2||Fw||²+||Cw||²
         <=.2<w,Pw>+12 B_w.
Now S²>=1-Y>0, hence S>=sqrt(1-Y) by operator
monotonicity, without assuming commutation of S,Y.
The scalar identity on the spectrum of Y is

    2(1-sqrt(1-Y)) = Y+Y²/(1+sqrt(1-Y))² <= Y+.293Y².

The denominator is >=1.85² (since sqrt(1-.274)>.85).
On chiral w, the exact native polar identity and
S<=7 imply, from NATIVE-LOCAL-KINETIC §3,

    e² <= 28 ||D w||² + 2<w,(1-S)w>.

The chirality equality here is literal:
(H0 H0*)^(1/2)=chir S chir, so its quadratic form
equals that of S on a chiral w. Combining the above
gives loss coefficient
.0252+1.0586*.0126 < .039 on e² and
1.0586*.126+12*.293 <3.65 on B_w.
The remaining Fbar coefficient is the actual on-site
chiral spin-color coupling.

For the three complementary plane pairs, the actual
native ordered gamma matrices restrict their Clifford
products on a Weyl space to equal or opposite imaginary
Pauli matrices, with a possible permutation/sign convention.
Consequently the corresponding real site coefficient
matrix has Frobenius norm sqrt(2)|pi_tau G|, where
pi_tau is the appropriate self/anti-self-dual projection
in the unordered-pair norm. The original color basis
e_a=i sigma_a (permuted) acts under the generator
i sigma_b/2 by the spin-one matrix -i epsilon on
complex color coefficients, up to the same orthogonal
axis/sign convention. The original normalization is
essential to the spin coefficient. For a unit spin-color
vector psi with color density rho, set M_ja=<psi,
sigma_j tensor J_a psi>, J_a=-i epsilon. On two copies,

    Σ_j sigma_j tensor sigma_j = 2 spinSwap-I,
    Σ_a J_a tensor J_a = colorSwap-|Omega><Omega|,

Omega=Σ_b e_b⊗e_b in the orthonormal coefficient basis.
On psi⊗psi the total swap is identity. The preceding
identities give
Σ_ja M_ja² = 2-Tr rho²-Tr(rho bar rho)
          = 2-2||Re rho||_F² <= 4/3,
since Re rho has trace one. By Cauchy the actual
coupling form is <=sqrt(8/3)|pi_tau G| times
||w(x)||² at the site. Altogether

    .961 e² <= 28 ||D w||² +
        Σ_x (sqrt(8/3)|pi_tau G(x)|+3.65 B(x)) ||w(x)||².

This is the original Faces(1) in the actual native
basis/normalization. It is valid on the full original
collar and permits the maximum plaquette chord at
locations where w is largest. It assumes no derivative
smallness of actual curvature or physical mass gap.

## 2. Exact threshold on a lifted pair of chiralities

The original discrete Green/Sobolev proof may be
checked separately. For compactly supported lattice
f on Z^4 use l(p)=4Σ sin²(p_i/2) and its constant
extension f_0 to centered unit cubes. Their
transform on [-pi,pi]^4 has multiplier
m(p)=prod_i sinc(p_i/2). For 0<x<=pi/2,
0<=1/(4sin² x)-1/(4x²)<1/6; monotonicity follows
from sin³x>=x³cos x (differentiate logarithm as
original Spectrum). Hence
1/l(p)-1/|p|²<=1/6. Also
1-|m(p)|²<=Σ(1-sinc²(p_i/2))<=|p|²/12.
It follows that
1/l(p)-|m(p)|²/|p|²<=1/4.
Drop the other nonnegative continuum Green
contributions and use the sharp four-dimensional
continuum Sobolev (Talenti) in the original normalization
S=8pi/sqrt6. Fourier Cauchy yields original Spectrum(1):

    Σ V |g|² <= [sqrt6/(8pi)||V||_2 + (1/4)||V||_infty] E(g)

for nonnegative finitely supported V, with E discrete
scalar forward-edge energy. Taking
V=|g|²/||g||_4² gives the original rough discrete
Sobolev bound. For a spinor lifted with one-step
neighborhood from the physical torus, extend its scalar
length by zero; edge unitarity gives E(|w|)<=e².
No momentum-space interpretation of the interacting
physical D is made in this scalar Green proof.

For actual total fundamental face deficit E<=27/4,
Jensen gives Σ_x |G(x)|²<=Σ_p d_p²<=8E. The two
Hodge projections split this norm, so at least one
chirality tau (chosen for this field once) has
||pi_tau G||_2<=2 sqrt E. Similarly
||B||_1<=8E, ||B||_infty<=6 epsilon²,
||B||_2<=epsilon sqrt(48E), |pi_tau G|<=sqrt6 epsilon.
For V=(sqrt(8/3)|pi_tau G|+3.65 B)/.961,

    ||V||_2 <= (6 sqrt2 + 3.65*.3)/.961 < 10,
    ||V||_infty <= (4 epsilon+3.65*6 epsilon²)/.961 < .08.

The Green coefficient 10 sqrt6/(8pi)+.08/4<.996.
Hence on that one chirality, every supported lifted
spinor obeys
.961*.004 e² <=28||D w||², i.e. e²<=8000||D w||².
The rough discrete Sobolev bound then excludes two
opposite chiralities both with overlap norm
o(||w||_4) supported on lifted boxes under this
total-energy threshold. No count on a single
chiral null space was assumed.

## 3. Actual finite propagation and free inverse

From the already identified actual spectral polarity,
slack 1-H²/256 has operator norm <=511/512 on the
original physical support. The coefficients c_k of
its binomial series obey 0<c_k<=1. Thus the cutoff
after k powers has uniform operator norm error
<=C(511/512)^k for the same literal D. Since actual
H has range one and H² range two, that polynomial
has range <=2k+1. A block of D at lattice distance
d>2k+1 is therefore at most the norm of the error.
Summing the polynomial number of torus sites at each
distance gives uniformly exponentially bounded
absolute row and column kernels and every fixed
position moment. This follows from the actual
literal binomial operator on admittance, not a
separate assumed locality of an auxiliary inverse.
If two physical fields and local spin frames agree
on a lift around an input support, the truncated
actions also agree exactly whenever every sampled
path stays in it; the operator norm comparison
of both tails is exponentially small in the
available radius.

A cutoff chi with Lipschitz constant C/m therefore
has [D,chi] operator norm <=C'/m by the first
position moment and the row/column Schur bound.
On input sites separated by distance >=m from the
region where chi changes, the commutator has norm
<=C exp(-c m), using the exponential tail rather
than the first moment. These are actual uniform
finite operator statements and include rough fields.

For clarity the free auxiliary D0 used in Extension
can be identified directly with the same native
half-overlap. On the flat periodic gauge field
with the auxiliary one AP spin direction let
L=2Σ sin²(p_i/2), l=2L, q=Σ sin² p_i and
s=sqrt((L-1)²+q). The exact free height is
c(p)²=(1+(L-1)/s)/2. Here s<=7 by the actual
Wilson bound, and s>=1 because with
u_i=sin²(p_i/2), s²=1+4[(Σu_i)²-Σu_i²].
If L<=1, q>=2L(1-L/2)>=L, and
c(p)²=q/[2s(s+1-L)]>=L/112=l/224.
If L>=1, c(p)²>=1/2>=l/32. Thus the uniform
lower bound c(p)²>=l/224 holds everywhere except
the excluded exact p=0 (by continuity there).
The auxiliary AP direction forces |p_i|>=pi/n
in some coordinate; hence l>=4/n². This gives
||D0^-1||_(2->2)<=sqrt(224) n/2 and
the free discrete gradient of (D0*)^-1 f
has two-norm <=sqrt(224)||f||_2.

Extend the free spinor by its actual signed copies
to a fixed number of periods, use a scalar cutoff
one on the central period of Lipschitz C/n, and
apply the rough discrete Sobolev bound above to
its length. The extra cutoff-gradient cost is
bounded by n^-1 times the first free inverse
estimate. This gives ||(D0*)^-1 f||_4<=C||f||_2
uniformly in n, hence by duality
||D0^-1||_(4/3->2)<=C. This checks the exact
free normalization in Extension(3); it is not
a physical lower gap estimate on the interacting
original D.

## 4. Actual rough small ball: logarithmic cutoff and extension

For original physical admissible fields on an
injectively lifted B_2R and fixed-width neighborhood,
take R>=r>=1, fixed A0<infinity, and assume the
total deficit of faces meeting B_R with r_p>=kappa
is <=27/4-eta, kappa R²<=epsilon0. The missing
small faces have individual E_p<kappa²/2, and
there are at most C R⁴ of them by the true finite
positive-face count. Thus choose C epsilon0²<=eta/2
so the full deficit on B_R is <=27/4-eta/2.

If no uniform power small-ball bound holds, for
each j choose an actual finite field/low projection
violation at C=j, alpha=1/j. Its K=R/r must
satisfy K^(1/j)>j and tends to infinity; a unit
low vector can be chosen with mass norm on B_r
at least j K^(-1/j). The physical |D| and the
spatial cutoff commute with chirality: D is normal
and chir D chir=D*, so D*D is invariant. Splitting
into the two actual chiral components and choosing
the larger ratio gives a unit chiral v still with
mu(r)=||1_Br v|| and log(1/mu(r))=o(log K),
||Dv||<=A0/R. This includes kernel vectors and
coherent mixtures; no physical rank condition is used.

Take disjoint logarithmic intervals [m,8m] at
ratios 16 with starting m in the range
[r K^(1/3), r K^(1/2)/8]. At least c log K
such intervals exist eventually, and the sum
of log(mu(8m)/mu(m)) over them is at most
log(1/mu(r)) by monotonicity. Pick one with ratio
1+o(1). Let chi equal one through 2m, zero from
4m, Lipschitz C/m, and w=chi v/||chi v||.
The actual kernel bounds of §3 give

    m||D w|| <= m A0/(R mu(m))
             + C sqrt(mu(8m)²-mu(m)²)/mu(m)
             + C m exp(-c m)/mu(m) = o(1).

Indeed inputs inside m and beyond 8m contribute only
the actual exponential commutator tail; the rest
is the selected annular mass and first moment.
The first term uses m/R<=K^-1/2 and
mu(m)>=K^(-o(1)); the last m>=K^(1/3).
The vector remains chiral and unit.

Choose T->infinity slowly enough that
T m||D w||=o(1), T<=K^1/4 (e.g. min of
K^1/4 and (m||D w||)^-1/2 when nonzero).
Take n=32*3^j in [T m,3T m].
Then n=o(R), n exp(-c m)=o(1) for every
fixed c>0. Between 10m and m sqrt(T) there
are arbitrarily many disjoint annuli
s<=|x|<=2s with two-unit margin in the
lift. The bounded actual full deficit ensures
one with deficit o(1). Its support lies in
B_R with all faces needed up to 3s,
s=o(n), and the actual w is inside B_(s/2).

Use the actual genuine cubical extension donor
Cubical Index (1)–(2), not a new field on the
physical sequence: it produces one smooth
SU(2) connection from the original edges with
exact edge transports and cube curvature bound
sup_K |F|²<=C sum_{p⊂K}E_p. The latter follows
from the actual fixed cube chart/tree and smooth
finite slab formulas, as original Extension.
The actual annular curvature integral is o(1),
so coarea gives a sphere rho in [1.3s,1.7s]
with rho ∫ |F_tan|²=o(1). On the unit sphere
the original Uhlenbeck small-curvature theorem
gives small W^{1,2} Coulomb gauges on two
overlapping balls, hence L6 boundary forms.
On a connected belt the transition derivative
is small in L6 by its actual gauge equation;
Morrey and a constant frame adjustment give
a small log transition, interpolated by a fixed
cutoff. This recovers a single small boundary
form as in original Extension. The resulting
boundary gauge need not extend inside the ball;
the extension is of the connection on its
possibly nontrivial bundle, not a forced
global trivialization. Radial gauge in an
inner collar identifies the continuous boundary
form and normal zero component, and the
outer radial pullback multiplied by a cutoff
zero at 3rho/2 has curvature L2 cost
O(||F_tan||_2+||alpha||_2+||alpha||_4²)=o(1)
on the rescaled unit shell by scale invariance.

The original shared translation x->x+lambda(x)z
(z in the centered unit four-cube, cutoff
lambda changing only through 1.12s–1.22s)
is a diffeomorphism with derivative I+O(1/s).
It leaves the exact core edges/frames unchanged.
A fixed square's squared holonomy chord is
bounded by its pulled-back tangential
curvature squared integral, by the standard
unitary swept-holonomy variation and Cauchy.
Transition squares lie in the thin original
annulus strictly inside the join and give
o(1) uniformly via the cube curvature bound.
For exterior squares, averaging this inequality
in the **one shared** translation z tiles
space at each square parameter with
multiplicity one per orientation, so the
total expected changed deficit is o(1)
from the actual thin annulus plus new exterior.
Select one common translation with this cost;
no independently chosen square frames/averages
are used. All changed plaquettes then obey
the full original collar, and the inside
unchanged faces have total cost <=27/4-eta/2.
The new ordinary periodic SU(2) links on side n
therefore have total deficit <=27/4-eta/2+o(1)
and are identity outside radius 3s in the
one exterior frame. This uses the genuine
cubical connection and Coulomb donor; it
does not assert their native formal replay.

The auxiliary spin line has one temporal AP
direction and spatial periodic signs as in
Cubical Index. On the physical lifted core
the original four-AP line is flat and can
be matched by an exact local change of spin
frame. A truncation of the actual polarity
at degree floor(s/10) thus agrees on w in
the core of the original and auxiliary
operator D' exactly (range 2k+1); both tails
are <=C exp(-cs) by §3. Hence
||D' w||=o(1/n).

By the genuine original Cubical Index theorem
on side n=32*3^j and one AP spin line, its
adjoint overlap index is four times an
integer, with nonzero index requiring
deficit >=9pi²/5>27/4. The new index is zero.
The equality to the continuum integer uses
the pinned cubical refinement/smooth-index
theorem, not an index guess from a small
physical original region. This is an
explicit mathematical donor of the present
analytic re-entry. On the actual auxiliary
GW half-overlap, D'+D'* =2D'*D' and
normality; anti-Hermitian part maps opposite
chirality at height 0<c<1 with squared norm
c²(1-c²). At c=0 chiral nullities agree by
zero index. Taking a minimum spectral value
in the given chirality (which is o(1/n))
therefore supplies unit v_+,v_- of both
chiralities with corresponding norms
||D'v_±||=o(1/n).

To localize either partner, select a dyadic
annulus b<=|x|<=8b (starting radii ratio16)
with 10s<=b and 8b<=n/10 and two-norm
of that vector o(1); such annuli are
arbitrarily many because n/s->infinity.
Let chi vanish up to 2b, be one from 4b,
Lipschitz C/b. On the auxiliary flat exterior
write the true free equation

    D0(chi v)=chi D'v+chi(D0-D')v+[D0,chi]v.

The middle term is exponentially small in
two-norm by exact truncated row agreement
outside the actual modified radius 3s.
The commutator on inputs away from the
annulus is also an exponential tail.
On annular inputs its two-norm is o(1/b)
by the actual kernel moment. Restrict
that output to |x|<=9b and use Holder
(count <=C b^4) to obtain o(1) in 4/3 norm;
its outside output two-norm is exponential.
Apply §3's free actual inverse bounds
(2->2 O(n), 4/3->2 O(1)), with
n exp(-c b)=o(1), to conclude
||chi v||=o(1). Thus both partners have
mass outside |x|<n/20 tending to zero
(the two chosen annuli may differ).

Finally cut each up to n/10, zero by n/5,
with Lipschitz C/n. The commutator on
the input inside n/20 is exponentially
small and on the remaining input is
o(1/n), by the same actual kernel bound.
The two chiral vectors of norm 1-o(1)
are now supported in lifting boxes and
overlap norms o(1/n). Their four-norms
are at least (1-o(1))/n by their volume.
This contradicts the one-sign energy
criterion of §2 and its rough Sobolev bound
on the actual auxiliary supported field.
We obtain the original deterministic
actual source estimate, for appropriate
fixed C,alpha>0,epsilon0,

    ||1_Br 1_[0,A0/R](|D|)||_(2->2) <= C(r/R)^alpha.

It applies on the original physical
all-AP supported operator, including
its exact zero modes and entire sharply
selected subspace; the auxiliary torus
construction never alters its source
measure, actual index, or support.

## 5. Link to the actual same-history moving observer

In the actual MovingObserver let
h=a^(511/512), R0=floor(sqrt(T)),
T=floor(y^1/8) (the T here is its
original box scale, not the auxiliary
extension parameter). On a site outside
the actual hot-face set H1, total
strong-face deficit in B_(2R0) is
<168/25<27/4. The threshold is
kappa=64 tau(y) with tau R0²->0
and the chosen lifting balls satisfy
the above source estimate. Apply it
with r=1, R=R0, A0=1 to the low
projection at 1/R0; for an arbitrary
spinor w split at that true height,
giving

    ||w(x)||² <= 2 C² R0^(-2alpha)||w||²
                + 2 R0² ||D w||².

This is the actual local regular-site
input of Concentration(3), not an
assumption that a cutoff spinor remains
spectrally low. Localizing in boxes as
original Concentration §2 is justified
by the actual exponential kernel
moments and bounded overlap: for
cutoff family chi_I, the pointwise
sum of squared cutoff differences is
<=C dist(x,z)²/T², hence the squared
sum of [D,chi_I] energies <=C/T²
by row/column moment and Cauchy.
Together with the actual hot trace
from the admitted joint tilt ledger,
it gives the original local low-mass
bound on the irregular physical site
set on the same selected positive sea
law, with the stated moving-observer
scales. The actual signed raw path
geometry and literal local energy/
variance relation are in the preceding
two separate source files. The true
common admitted primary law and
selected corrected fitted chronology
remain inputs, as do the original
cubical/index/Coulomb donor theorems
and strict native source implementation.
No unconditional complete source or
score is asserted.

## 6. Actual same-history hot trace, noise events and localization bound

Keep the corrected admitted same physical fitted bank of HISTORY.
Its genuine selected running-center donor is original Schedule
Stationary(1): on this fixed plateau
c_N-c_s=(3/pi²)(N-s)log L+o(N). HISTORY's actual fitted
solution satisfies |beta_j-c_j|<=r_j with
r_j=x_j/(1+log x_j)^30=o(x_j).
Since log(1/a)=(N-s)log L+O(1) and
y=x_s+(N-s)(11/(3pi²))log L, the actual
z_bare=beta_N+2kappa satisfies
z_bare/log(1/a)->3/pi² and z_bare/y->9/11.
This uses the original primary gauge/matter endpoint
theorem on the fitted bank, not the weaker charged
source estimate for the mass insertion. On moving
levels j between t and N, their true real beta_j
are bounded above and below by positive fixed
multiples of y. These are the actual raw history
couplings, not a new independent noise law.

The local signed inverse moment on that very positive
physical sea follows in admitted analytic scope from
ACTUAL-JOINT-TILT-LEDGER: for the actual fixed row f
and deterministic face box B_x,
E_m[Z_Bx ||fK_m||²]<=F_N, log F_N=N^{o(1)}.
The exact physical spectrum of K_m=(1-D)D_m^-1 has
squared value (1-c²)/(c²+m²(1-c²)) on each original
height c. For c<=h=a^(511/512) and m<=a<=h
this value is >=1/(4h²) eventually. Thus
E<=4 h² K_m K_m* as a literal matrix inequality,
including c=0 (m>0). At the original hot site
threshold 168/25, use pi<22/7 to check
(.99)(3/pi²)(168/25)>2+1/64.
The hot indicator is bounded by a^(2+1/64) Z_Bx.
With M=Tr(E 1_H1 E), the actual one-row tilted
expectation is used before summing the fixed
12(d/a)^4 physical rows, giving

    E_m M <= 48(d/a)^4 h² a^(2+1/64) F_N
           <= C_d F_N a^(3/256),
    P_m(M>a^(1/256)) <= C_d F_N a^(1/128).

There is no separate event estimate for each low eigenvector.
On its complement, ||1_H1 v||²<=a^(1/256)||v||²
holds for every v=Ev by positivity of the same matrix
trace, even at ties and zero modes.

For the true raw moving history, the physical selected
path law is unchanged by the auxiliary corrected
frame (construction MASK/PRIMARY). The actual
normalized bond noise on each step, conditional on
the previous finer data and the shared predictor
outcomes, has the original Haar-translated density
proportional to exp(-kappa_noise beta_j r²/2),
kappa_noise>0 fixed on this plateau. The physical bare
massive Pfaffian and gauge weight precede all these
normalized subsequent raw draws. Therefore their
conditional law is not reweighted by an occupied
marked source or by the source estimate used above.
The radial SU(2) probability density
2 sin²(phi)/pi, r=2 sin(phi/2), gives Haar ball
probability >=c beta_j^-3/2 at radius beta_j^-1/2;
the normalization integral is correspondingly
>=c' beta_j^-3/2. At discrepancy threshold
delta0=y^-chi, chi=alpha/64, the actual
single-test conditional failure probability is
<=C y^(3/2) exp(-c y delta0²).
This bound holds uniformly for all actual shared
predictor choices. Within a step the distinct
positive bonds have the true product conditional
law. Across steps condition successively beginning
with the last actual draw. Thus for k prescribed
distinct tests, with the deterministic full query
roster chosen before field draws, the conditional
product bound is the kth power of this estimate.
No independent predictors or independent raw
copies are substituted.

An enlarged deterministic microscopic box as in
actual History §2 has <=C T^4 positive bare faces
and <=C T^4(1+log y) potential positive-bond tests,
where T=floor y^(1/8) is the observer box length.
Take k=ceil(A y^(2chi)) for a fixed large A.
For >=k strong microscopic face failures at
threshold delta0>64 tau eventually, use the *same*
actual bare tilt on the whole face roster:
P_m(event)<=F_N exp(-.99 z_bare k delta0²/2).
There is no choice-of-subset multiplier for
this bound. For >=k raw discrepancy tests,
the above product bound and the deterministic
roster count give exp(C k log y - c y k delta0²).
Since k delta0²>=A, k log y=o(y),
log F_N=o(y), and the actual z_bare/y->9/11,
a fixed sufficiently large A makes both exponents
beat 6 log(1/a) eventually. Union over at most
(d/a)^4 actual boxes gives failure probability
<=a (after increasing the common delay).
This is the original noisy-history rarity on
the same actual positive massive sea, under the
genuine raw history donor and physical fit.

Each failed test can make a root irregular only
within C R microscopic distance; the roots are
R-spaced and each irregular root contributes its
entire true possible input-site set of size <=C R^4.
The necessary enlarged hull counts are deterministic
and include all actual repairs/predictor/query
choices from original History §1. Hence on the
all-box event the actual site set A satisfies

    |A ∩ box I| <= C y^(2chi+4gamma),

gamma=chi/32, R=L^(N-t)<=y^gamma, by the two true
counts above and actual disjoint children. Intersect
with the hot trace event; its complement has
probability <=a+C_d F_N a^(1/128)<=a^(1/256)
eventually. All these are genuine finite measurable
predicates of the same physical raw history and
spectral matrix; no field-dependent face roster
was used in any individual tilted bound.

To check the remaining localization estimate
quantitatively, choose original box cutoff chi_I
one on I, support in a fixed T enlargement,
Lipschitz C/T, with bounded overlap. Uniform actual
row/column kernel moments in §3 and
Σ_I |chi_I(x)-chi_I(z)|²<=C dist(x,z)²/T²
give by Cauchy–Schwarz over z and then the actual
column weighted sum

    Σ_I ||[D,chi_I]v||² <= C T^-2 ||v||².

The full squared localization sum consequently
satisfies Σ_I ||D(chi_I v)||² <=
C (||D v||²+T^-2||v||²), and the sum of
||chi_I v||² is <=C||v||².
For a low v=Ev use §5 at each x in
(A ∩ I) outside H1 on the localized spinor
chi_I v (not asserted to be low). Summing with
the actual cardinal bound on A ∩ I gives

    ||1_(A \ H1) v||²
        <= C y^(2chi+4gamma)
           [ R0^(-2alpha)+R0²(h²+T^-2) ] ||v||²
        <= C y^(-6chi+4gamma) ||v||².

Indeed R0~T^1/2 and T~y^1/8, so
R0^(-2alpha)=O(y^-alpha/8)=O(y^-8chi),
and R0² T^-2=O(y^-1/8) <= C y^-8chi
since alpha<=1. The h² term is geometrically
small. Add the hot trace bound to get the
original simultaneous actual low-mass control
a^(1/256)+C y^(-6chi+4gamma) on 1_A. This is
exactly the input of the literal physical
local-energy/direct-path variance calculation:

    G(v)² <= [28 h² +120 y^-chi +a^(1/256)
                    + C y^(-6chi+4gamma)] ||v||²,
    ||v||²-||R²bar B v||² <= C y^(-7chi/8)||v||²

on the true good event. Here W<=1/2 on the
collar and W<=60 delta0 outside the actual
four-bond enlarged irregular set; this is
the actual local W bound in NATIVE-LOCAL-
KINETIC, not a globally weak plaquette
assumption. The last bound follows from
actual variance plus DIRECT-PATH-GEOMETRY and
delta²=y^-chi, 4gamma=chi/8. At the original
onset it implies
E P_t E >=(1-y^(-chi/2)) E,
and every vector in ker B_{t,N} has physical
kinetic form >=(1-y^(-chi/2)) a^-1/256||v||²
by the original uncut Gram argument. The event
probability is the actual one above. This
is the original moving level high-complement
analytic conclusion on the admitted corrected
bank, not a fixed-physical-level bound or
a physical mass gap. Absolute exceptional
weight uses the original fixed-degree actual
source row/incident comparison inputs of
MovingObserver/sources.md; their unproved
native/actual source obligations are not
inferred merely from this probability estimate.
The complete actual fitted common native
history and full U04/U05 dependencies,
as well as strict formal bridges, remain.

## Independent exact checks

The finite check_rough_faces.py confirms the original native
gamma matrices give the claimed 24-input row Gram and the
actual Weyl sign convention: gamma grading + selects Hodge
sign minus and grading - selects Hodge sign plus in the
fixed 0,1,2,3 axis orientation. It checks the exact spin and
color swap matrices, cyclic face signs, and all the indicated
finite numerical margins as rational inequalities (including
a lower bound on pi by the alternating Machin arctangent
series). This is an independent algebra/numerical-constant
diagnostic, not a native formal proof of the concentration or
of the genuine cubical index and Coulomb gauge donors.
