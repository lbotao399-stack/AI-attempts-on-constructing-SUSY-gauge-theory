# Actual stationary color Haar and signed physical spin/axis symmetry

Pinned actual main 45ce40323324dbb3897467e97e394b13cbe824d3,
Paper.Step02/Paper.Symmetry exact spin and Step01 Pauli.
The original native ActualStationaryGraphHav432 /
ActualStationaryScalarHav432 and actualStationaryHPin
definitions are missing from the pinned native source tree.
This is a direct constructive replacement matching the
original visible numerical/read interfaces, not claimed
definitionally equal to an absent module or strictly replayed.

## 1. Exact normalized Haar projector in original color coordinates

Original Paper.adjoint(g)_ab=(1/2)Tr(σ_a gσ_b g*) is the real
orthogonal adjoint representation in the original Pauli basis.
Tr(σ_aσ_b)/2=δ_ab, no extra √2 or i in the color index norm.
The based curvature value is the original
−(1/2) Re Tr(i σ_a U_loop) times its signed incidence, so
under rooted gauge conjugation its three real coordinates
transform by exactly Ad(g). Since SU2 adjoint covers SO(3),
normalized SU2 Haar projects each measured color tensor
onto its SO(3)-invariant subspace. In the original numerical
graph coefficient formula, measured B has k curvature
argument slots and two open color indices, the former
are first and latter last in the explicit tensor. Both
contragredient and fundamental adjoint are the same real
orthogonal action. At degree1 it is rank3 and at degree2
rank4. The scalar pair rank2 projector is δ_ab/3.

Rank3 invariant is span epsilon_abc (3⊗3=1⊕3⊕5;
there is exactly one copy of 3 in 3⊗3, antisymmetric).
Its squared norm is 6 in these actual coordinates.
Thus exact Haar T is epsilon <epsilon,T>/6.
No extra sign from moving odd exterior factors here:
this is the color tensor projection, in the existing
ordered argument/output indices. Sign of epsilon's
chosen orientation cancels between both copies.

Rank4 invariants are the three δ pair products D0=δ01δ23,
D1=δ02δ13, D2=δ03δ12, dimension3 by multiplicity-one
decomposition 3⊗3=1⊕3⊕5. Actual Gram diag9 off3,
G=6I+3J, inverse (1/6)I−(1/30)J. Thus
P(T)=sum_{i,j} D_i (G^-1)_ij <D_j,T>.
Exact orthogonal projector, Haar equals it by normalized
compact group invariance. Scalar closed degree2 has
no two extra spin color ends, projector δ/3 (if its
original measured scalar tensor is already color-traced,
do not apply a second 1/3). The original graph
actualStationaryGraphColorAverage is applied once to
the measured tensor before H/translation; subsequent
based loop transports use original full color blocks
and actual endpoint transport. Numerical matrix
entry exposure is only after this full color
projection/grouped path, as original.
The enclosed explicit formula avoids arbitrary
Haar weights and numerical sampling.

## 2. Actual physical signed hypercubic spin, no arbitrary Pin

Use the **literal** original 4×4 Paper.gamma and gammaFive.
Paper.Symmetry.realForm is J=[[0,1,0,0],[-1,0,0,0],
[0,0,0,1],[0,0,-1,0]]. It obeys J bar gamma=gamma J
and J gammaFive=gammaFive J, J unitary. Do not use chargeConj
or the sign-modified heat target J. A physical axis flip
is U_j=gammaFive gamma_j (unitary, conjugates just gamma_j
to negative). An axis transposition (i,j) has normalized
unitary U_ij=gammaFive(gamma_i−gamma_j)/sqrt2,
with U_ii=I. Direct Clifford algebra gives
U_ij gamma_i U_ij*=gamma_j and vice versa, all other gamma
unchanged. For any original signed channel h=(p,positive),
decompose p by fixing each input position in increasing
order: for current f find j=f^-1(p(i)), right-compose
with swap(i,j). Append this actual word; product Pin
matrices in that order gives p, then right-multiply
negative-axis flip factors. Therefore
   R_h gamma_i R_h*=sign_i gamma_{p(i)},
   R_h gammaFive R_h*=det(h) gammaFive.
All 384 physical channels tested with literal original
gamma matrices, exactly Gaussian integer arithmetic using
unnormalized swap numerators and exact norm factor 2^m.
Our real phase convention is J bar R=R J, also checked.
Any original unitary implementing the same physical
Clifford action differs by one unit complex phase:
the gamma matrices generate M4(C), by irreducible Clifford
matrix basis, so the central commutant is scalar.
That phase cancels in graph conjugation R B R*.
We do not infer such phase irrelevance for arbitrary
external Fock lift or odd raw spin terms. The action
here is the actual stationary **even graph**.

For actual h coord destination p(i), spatial map
y_{p(i)}=t_{p(i)}+sign_i x_i on the original periodic
coarse lattice. Its inverse is x_i=sign_i(y_{p(i)}−
t_{p(i)}). A transformed positive link for negative
axis reads stored predecessor y−unitStep_{p(i)} and
inverts its stored value, true full signed raw input.
The lift transforms by corresponding sign/permutation
of each integer component, not a shortest displacement.
The original complete physical read map is pulled
by this **positive stored predecessor** map before
constructing the periodic degree bank; no second
spatial transformation of the finished reads.

## 3. Original spin reality, improper and AP sequence

The original visible numerical proof
ActualOldStationaryDegreePathReadAgreement432 and
Step05ActualFirstMeasuredStationaryGraphBorel432
define the exact order: color-projected periodic
degree bank on h,t pulled field; spin reality
average (A + J conjugate(A) J*)/2; if improper
det(h)=−1 take −adj of this entire averaged bank
(conjugate transpose swaps both endpoint order and
lift/reverses read list), then push by R_h and its
adjoint at original spatial inverse endpoints.
Spin pushes retain summed internal s,u spin indices
as part of original path label, preserve complete
read list and positive length weight. The improper
minus is not a second curvature sign and is NOT
applied to scalar closed term. True scalar H
average just uses spatial/color invariant scalar
values with actual signed physical route/curvature
orientation and coefficients, no open spin Pin.

Average over the literal all 24×16 channels and all
original coarse translations, factor exactly
1/(384*card(Paper.Lattice N)), after original color
normalization. Keep actual measured tensor frozen,
do not fit independently in each image. Finally
restore the actual physical original AP sign once
from output root and transformed integer endpoint
lift / stride; exact stride divisibility from
original measured path, do not floor an unrelated
lift. Use actual canonical route of that integer
lift (NOT shortest modulo displacement) because
AP parity depends only on same integer lift:
actual stored predecessor handles negative steps.
This is original actualFirstHeldStationaryAveragedDegree
formula. Gauge based curvature and winding loops
are gauge-periodic and never receive spin AP.
Tests show same-lift noncanonical path parity equals
canonical route and adding one period flips sign
with identical periodic endpoint, so winding sign
cannot be erased. The attached explicit path bank
builder uses the original full measured periodic
coefficient callback, actual h,t pull field and
read map, then exact reality/improper/spatial/restore
order. That numerical measured callback is still
the actual fixed G1/G2/R source to bind; this is
not a newly fitted tensor.

## 4. Scalar measured color-reality and actual H root

Original Step05-ActualFirstMeasuredStationaryScalarBorel432
uses actualStationaryScalarColorReality on the measured
R tensor, followed by actualStationaryScalarPairValue on
h,t pulled field. The original paired unit metric source
ActualOldStationaryScalarMetric432 shows the literal
coefficient 1/(N^4*384) for each H-root key, not another
spin-volume division. Thus take (B+bar B)/2 then rank2
color projector on the two measured curvature-color
slots of R; evaluate both actual based loops at that
root on the physical pullback and use that exact
translation/H coefficient. This is real projection only
on frozen zero-wave stationary tensor, not conjugating
the current complex contour Log. Physical closed output
root is actualSpatial h t root and the original diagonal
scalar root-slot assignment must still be decoded
(no arbitrary spin slot asserted). The complete two
based reads are pushed by the physical positive stored
read map, preserve original signs; no Pin or AP.
For Jcl use the already fixed original output [step]
gauge history unit coefficient and color dot product,
no repeat color projector. uf from the full measured
moment has the original separate 18*|roots| normalization
and factor2; that is NOT a second per-path R/J averaging
denominator. Actual Scl belongs external raw output
and +uf Scl, whereas R/J at repaired Ustar, positive Log
actual W/X, R negative stationary sign. These roles stay
distinct.

## 5. Diagnostics and scope

verify.py uses exact integer complex gamma algebra
for all 384 h, verifies unitarity up to exact swap
normalizer, true Clifford and chirality images,
original realForm, and signed stored link geometry.
Exact rational Gram/inverse, idempotence and
invariance under nonsigned SO3 rotation check the
explicit Haar projectors (rank3 and4). verify_ap.py
checks the actual integer-lift spin parity on
periodic cuts incl genuine wrap. These are exact
finite diagnostics, not the full native proof.
Source candidate for the missing H average and
color projection declarations, not an original
same-name module claim or complete measured
tensor population. Actual measured grouped Ward-null
coefficients on the original fixed −1 stationary
source still the next necessary full native gate.
No score claim.
