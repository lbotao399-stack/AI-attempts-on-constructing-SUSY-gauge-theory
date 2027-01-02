# Actual composite-current row channels and exact finite read criterion

Source head for Paper/Target, Step01, Step02, Step24:
986dd35e0c0c930b90b0cd5886fb066ff7126be0. Also exact external receiver
TargetReconstruction.Statements.ConservedFromBreaking at
143b02dca0fe8ce575dfdce06e28e3d7daddbf3b, blob
c0f4f1407ea901c8859ace6715dbf59fb27a5a03, and
TargetReconstruction.ConservedFromBreaking.Rows on that head.
PR #3083 (head f4e11ff7527569c24427347040a75faffded11f8 as read)
uses these via CurrentReadOnM/currentReadOnMFromRows. This is a
mathematical source test and constructive row family, **not** a
selection of the physical external Z, a proof of the raw Z's
equivariance, or score credit. The exact source matrices and the
rank certificate are independently replayed by the companion
Python scripts.

## 1. Exact independent field-strength space and definition of rows

Paper.Target defines strength for rho,sigma,s in Fin4; the literal
plaquette field obeys F_{sigma,rho,s}=−F_{rho,sigma,s},
F_{rho,rho,s}=0. The exact external RowsRead imposes this on all
test vectors, including the repeated-index zero, via the same
antisymmetry relation. Use the six ordered independent pairs
(rho<sigma) in lexicographic order and the four spin indices in
Paper.Step02.gamma order. Thus the independent input is C^24.
The embedding E into the 64 addressed strength species applies
the signed antisymmetric duplication; E* E=2 I. Let
R=E*/2, so R E=I. For a general physical parity-preserving 64 by
64 strength block Z_F, only

    Z_eff = R Z_F E

enters the two independent current row contractions. This formula
does not assume that output rows of the actual Z_F already preserve
antisymmetry. The bilinear block cannot contribute by parity.
For a chosen antisymmetric strength normalization one can lift
back by E Z_eff R (arbitrary on the unused complementary space).
No factor of 2 is lost or double-applied.

Let gamma be exactly the Hermitian Euclidean matrices in
Paper.Step02; they square to one and anticommute at differing
indices. Use the independent pairs with the original full ordered
sum factor two. Define three rectangular matrices by the following
blocks at column pair (rho,sigma):

    G_(rho,sigma)       = 2 gamma_rho gamma_sigma,
    J1_(mu;rho,sigma)   = 2 gamma_rho gamma_sigma gamma_mu,
    J2_(mu;rho,sigma)   = 2 gamma_mu gamma_rho gamma_sigma.

G is 4 by 24, J1,J2 16 by 24 with output mu then alpha.
Paper.Step24.current is J1 applied to the literal independent
strength spinor vector; the alternate current in Target uses J2.
The phase needed to compare the Minkowski labels to this Euclidean
basis is **−i**, not 1. The external RowsRead text explicitly asks

    −i (z J1+y J2) Z_eff = row(zz_α J1+yy_α J2).

The source theorem flow_eq proves the time phases from
diracGamma and timeFactor, and rows_apply plus field_flow identify
the actual local observables. For row identity at every α it follows
that the corresponding CurrentReadOnM is exactly zero at each
cutoff using actual F.IsTarget and same normalization, via
currentReadOnMFromRows (or the full currentReadFromRows).
No separate positive covariance estimate is needed for this purely
algebraic sufficient case. BreakingVanishesOnM is a separate premise.

## 2. Two mutually orthogonal current channels and the spinor contact

Let Γ=(gamma_0 ... gamma_3) be the 4 by 16 gamma-trace map.
ΓΓ*=4I. Write O_s=Γ*Γ/4 (gamma-trace rank4) and
O_t=I−O_s (gamma-traceless rank12). Then

    J2=Γ*G,          G G*=24 I,
    Γ J1=0,           J1 G*=0,
    J1 J1*=32 O_t,   J2 J2*=96 O_s,   J1 J2*=0.

Proof with the original factors: for a Euclidean gamma-bivector
K=gamma_rho gamma_sigma, K*=−K and K K*=I.
Conjugation by K changes the sign of gamma_mu exactly when mu is
one of that pair. Three of the six pairs contain each mu, hence
their sum on one vector gamma vanishes, giving J1 G*=0.
For two distinct gamma indices, four pairs contain exactly one
index and two pairs contain both/neither. Their sum on
gamma_mu gamma_nu is −2 gamma_mu gamma_nu. On the diagonal each
conjugation is identity and the sum is 6I. With the common factor
4 this gives the diagonal block 24 I and off-diagonal block
−8 gamma_mu gamma_nu of J1 J1*, namely 32 I−8 Γ*Γ. For ΓJ1
the analogous conjugation sum over the four gamma_mu on a
bivector has two signs positive and two negative. These are the
actual Euclidean Clifford signs; the factor 96 for J2 follows
from Γ* G G* Γ.

Consequently on the independent strength coordinates

    P_t=J1*J1/32,   P_s=G*G/24=J2*J2/96,
    P_o=I−P_t−P_s

are mutually orthogonal Hermitian projections of ranks 12,4,8.
Both current rows vanish on P_o. The contact transformation of
the bilinear uses only G: Paper.Step24.variation_bilinear is
−beta P_chi G F, with P_chi=(1±gammaFive)/2, constant −6
unchanged. This follows because the chiral projector commutes
with gamma_rho gamma_sigma. The two chiral contact rows hence
live in P_s, not in P_t. Positive mass/current Gram of one
channel cannot by linear algebra establish the normalization or
nonvanishing of the other.

A simple sufficient exact row family is
Z_eff=ζ_t P_t+ζ_s P_s+P_o W for any W,
yielding zz=−i z ζ_t, yy=−i y ζ_s. Entries invisible to both
current rows do not need to be zero for the finite read.
If ζ_t,ζ_s nonzero and the restriction P_o W to its own
domain invertible, this Z_eff is invertible by triangular block
form. This is a concrete permissible class algebraically, not a
justification of any selected cutoff correlation limit.

## 3. Strong exact proper-rotation commutant criterion

Let C_+ be the diagonal chirality projector on the four spin
indices, repeated on the six input pairs; C_−=I−C_+.
All P_t,P_s,P_o commute with C_±. The six nonzero
projectors P_channel C_± have ranks 6,2,4 in each chirality.
For the proper signed coordinate rotation by a quarter-turn
in plane ij, use the actual Clifford spin numerator
S=I+gamma_i gamma_j (unitary after division by sqrt 2);
its conjugation action sends gamma_i→−gamma_j,
gamma_j→gamma_i and fixes the others. Its real vector rotation
V is therefore the corresponding signed permutation,
with exterior two-form representation Λ²V. On the input
strength-spinor coefficients the action is
R_ij=(Λ²V)⊗S; the scalar division by sqrt 2 does not affect
any commutator. Use the generator planes (0,1),(1,2),(2,3),
which generate proper signed permutations. The exact
three complex Gaussian-integer matrices R_ij commute with
all six projections; this also follows from Clifford
equivariance and chirality preservation.

The independently replayed finite-field elimination of the
commutator linear map (24² columns, each generator gives 24²
equations vectorized) at p=1009, i mapped to one root of −1,
has rank 570. This is a lower bound for the rank over
Q(i) and C: a nonzero modular minor lifts to a nonzero
Gaussian integer minor. Six independent commuting projections
give the upper bound 576−6=570. Hence the complex commutant has
dimension exactly six, with those projections as a basis.
There is no hidden multiple-copy mixing within this specific
proper lattice Clifford representation.

It follows that if the **actual** selected Z_eff is equivariant
under these proper signed rotations, it necessarily has the form

    Z_eff = sum_channel,chi ζ_(channel,chi) P_channel C_chi.

Each γ triple flips chirality, whereas G (two γ) preserves it.
Thus for output spin α of chirality chi,

    zz_α=−i z ζ_(t,−chi),     yy_α=−i y ζ_(s,−chi)

is the exact source RowsRead, allowing different chiral
coefficients exactly as its signature permits. The corresponding
bilinear contact normalization uses ζ_(s,chi) of its own chirality,
not the spinor index of the opposite current. If the separate
physical charge/contact normalization is selected, it must use
these same ζ data. For diagonal bilinear Z_B one recovers the
finite chiral contact ratio −q beta Z_B,chi/ζ_(s,chi)
where ζ_s nonzero; the independent current coefficients retain
the time factor and both channels. An off-diagonal Z_B mixes
chirality transformation rows, and cannot be dropped without
an actual quotient or normalization argument.

Important limitation: the *forward plaquette fields* at x in
Paper.Target are not exactly covariant as a closed onsite
24-dimensional family under all signed axes, because a negative
axis introduces a translated/backwards plaquette and the actual
parallel transport. The algebraic representation above is the
Clifford tensor action on the labels. Gauge-field covariance of
the finite measure alone does **not** imply that the selected Z
commutes with it. The raw forward-link reversal/shift from
ACTUAL_LOW_CUBIC_TRANSPORT must be controlled in the actual
renormalized source if one uses that symmetry to select Z.
Likewise no result here identifies the actual RG scaleZ with
the external physical composite normalization. Full physical
covariance/selected matching is still a substantive condition.

## 4. Residual and its actual scalar receiver if exact reading fails

For a general parity-preserving actual Z_eff test the projected
row defects directly. E.g. for a common scalar per channel choose
the Hilbert-Schmidt least-squares values

    ζ_t=tr(P_t Z_eff)/12,    ζ_s=tr(P_s Z_eff)/4;
    D_t=P_t Z_eff−ζ_t P_t,  D_s=P_s Z_eff−ζ_s P_s.

With zz=−i z ζ_t and yy=−i y ζ_s the full row defect matrix is
−i(z J1 D_t+y J2 D_s). By orthogonality of the output ranges,

    ||defect||_F² =32 |z|² ||D_t||_F²+96 |y|² ||D_s||_F².

For chiral row coefficients use the same formula separately on
P_channel C_chi, replacing rank 12,4 by 6,2 and projecting each
output chirality (orthogonal). These are exact identities, not
heuristic fits; any off-diagonal mixing remains in the residual.
For the raw strength field the row coefficient absolute sum is
at most sqrt(24) times that whole Frobenius defect.

On the original selected finite scalar law where the literal
strength receiver has actually been bound, each such residual row
is an outgoing or literal incoming fixed-degree polynomial with
one raw strength coefficient. On true incoming Lace the same
actual plaquette tame bound gives its coefficient price
C tame(beta) sqrt(24)||defect||_F, times the actual external
mixed-mark cost and any true outgoing transfer factors.
The actual joint Gall normalized estimate in ACTUAL_MARKED_RARE
then applies with 4 y0(1+baton) max(1,kappa)^d / goodShare,
and the original flagged error is separately priced by
4 Eflag/(drip goodShare) times its true coefficient cost.
For a true coarse outgoing row use the original repaired/raw
strength agreement or its separately controlled conditional
failure as in that packet; do not borrow the fine tame factor
without that event. Time smearing carries the original a^4
per insertion and the actual finite test-function sums.
This is a source-specific quantitative criterion for approximate
RowsRead if the actual Z residual and other marked coefficients
fit the rates. It does not control arbitrary M labels outside
the proven scalar receiver, nor prove selected physical Z
bounds, n→∞ cutoff convergence or all-depth limits.

A symmetry-adapted Z can in principle be chosen by resolving the
six channel amplitudes from the actual common marked Gram, with
the same covariance and external source comparison. In the
absence of those quantitative source inputs, replacing the
chosen Z by this algebraic class would change the physical
normalization and can change mixed correlation limits. No such
replacement is made. The #3083 breaking, algebra, flux and
annulus premises are untouched.
