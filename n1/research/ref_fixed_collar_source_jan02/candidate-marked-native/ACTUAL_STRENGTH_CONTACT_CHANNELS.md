# Exact literal strength and supercurrent contacts; forward/clover obstruction

Source 986dd35e0c0c930b90b0cd5886fb066ff7126be0:
Paper/Supervariation, Step24, Target, Vary and Step02. This
packet is an exact finite Grassmann/operator contact calculation
using the physical site's forward plaquette. It supplies a
root-anchored gauge-force receiver and a concrete comparison
criterion for the actual clover alternative. It is not a
proof of renormalized contact cancellation or a Ward limit.

## 1. Literal same-site contact, with ordered odd terms

Write the literal fundamental plaquette P_{rho,sigma}=a0 I+
i sum_c F_c sigma_c at fineSite x, with real a0,F_c. These
F_c are exactly Paper.Target.fieldStrength. The raw
turnLink is Paper.Vary.arc(a,t) U at the chosen stored
positive link; its derivative is i sigma_a U, with no
factor of 1/2. At the first plaquette link mu=rho
the P derivative is i sigma_a P, whereas at the
final inverse anchored positive link mu=sigma it is
−P i sigma_a. Thus for distinct rho,sigma:

    linkSlope_(x,mu,a) F_b =
       1_(mu=rho)(a0 delta_ab + sum_c eps_abc F_c)
      +1_(mu=sigma)(−a0 delta_ab + sum_c eps_abc F_c).

This follows by the trace of two/three Pauli matrices.
Both eps signs are PLUS. Other anchored positive links
give zero. Repeated rho=sigma gives zero identically,
and swapping rho,sigma reverses the full formula.
At distinct fermion sites, the doubled-grid support
argument of Step24.strength_far applies. In particular
fineSite x has coordinates 2x+1, not a whole gauge-grid
translation invariant gluino lattice.

Use the literal definition of Paper.Supervariation.variation:
linkSlope O MULTIPLIED ON THE RIGHT by turnField
= sum_t gamma_mu(alpha,t) lambda_t^a, plus scalar
gluinoShift times the right Grassmann derivative of O.
No independent Grassmann variation parameter is moved
through O. For the specific O=F_{rho,sigma}·lambda_s
the resulting exact same-site variation is

    a0 sum_a,t (gamma_rho−gamma_sigma)_(alpha,t)
                  lambda_s^a lambda_t^a
  + sum_a,b,c,t eps_abc F_c
           (gamma_rho+gamma_sigma)_(alpha,t)
                  lambda_s^b lambda_t^a
  − (beta/2) sum_a,i,j
            F_{rho,sigma}^a F_{ij}^a
               (gamma_i gamma_j chargeConj)_(alpha,s).

The last term uses the original FORWARD gluinoShift,
with C^-1=−C in that convention. The order lambda_s
then lambda_t is the actual linkSlope O * turnField
order; writing it backwards without its sign would
change the following contact coefficients. It is the
right derivative of a single lambda, so the last term
has exactly the displayed minus sign. The same relation
extends to the original ordered products by Step24.variation_mul,
with its exact parity sign, not by an ungraded product rule.

## 2. Exact complete degree-two spin/color singlet basis

Use the original C=chargeConj and gammaFive from Paper.
For a same-color-contracted spin bilinear with coefficients
M_st only its antisymmetric part contributes. The six
antisymmetric four-by-four spin matrices

    B_+^mat=C P_+,   B_-^mat=C P_-,
    K_nu=C gamma_nu gammaFive,   nu=0,...,3

are an orthogonal basis of the antisymmetric matrices
under the complex Hilbert-Schmidt coefficient inner
product. Their squared norms are 2,2,4,4,4,4.
This is verified with the literal matrices, and follows
from C gamma_mu^T=−gamma_mu C, C²=−1,
gammaFive anticommutation with each gamma, and the
Clifford traces. All K_nu here are antisymmetric;
this is a spin/color contact basis, not an assumption
that the four axial-vector operators belong to the
published target's two bilinear labels.

Define the actual centered physical bilinears B_± of
Paper.Target.latticeField, retaining subtraction −6.
Their raw bilinear parts are B_±+6. Denote
R_nu=sum_{a,s,t}(K_nu)_(s,t) lambda_s^a lambda_t^a
(no additional constant is introduced). At flat the
first term in §1, without a0, decomposes exactly
with A=gamma_rho−gamma_sigma:

    sum_chi c_chi (B_chi+6) + sum_nu d_nu R_nu,
    c_chi=−(A C P_chi)_(alpha,s)/2,
    d_nu= sum_t conjugate((K_nu)_(s,t)) A_(alpha,t)/4.

Indeed the original coefficient matrix has row s
equal A_(alpha,·), with all other rows zero.
Projection onto the six skew matrices gives these
coefficients; the skew part is recovered completely.
This finite decomposition does not require a
physical expectation value or divide by a Pfaffian.
The scalar component contains the explicit term
6(c_++c_-)=−3(A C)_(alpha,s). Multiplication by
the nonflat a0 factor preserves this decomposition
for each individual pair with its own a0.

The epsilon term of §1 uses two DIFFERENT color
indices and is not included in the singlet basis
calculation above. The F-weighted antisymmetric
color bilinear and the beta F F term are independent
channels of the exact contact. Do not silently
replace the first by a singlet or remove the second.

## 3. Exact current contact matrices (both gamma orderings)

For the leading flat gauge contact of J1 current
S1_(mu,alpha)=sum_{rho,sigma,s}
 (gamma_rho gamma_sigma gamma_mu)_(alpha,s)
 F_{rho,sigma}·lambda_s and J2 current in the exchanged
gamma ordering, the current output index is alpha
and the supersymmetry variation index is b below.
Set Gsum=sum_nu gamma_nu, and I4 the identity.
Use the full ordered rho,sigma sum = twice the
six distinct independent r<t pairs.

The exact coefficients of raw chiral bilinears
B_chi+6, written as matrices with row b (variation)
and column alpha (current), are respectively

    C1_(mu,chi)=(gamma_mu Gsum+2 I4) C P_(−chi),
    C2_(mu,chi)=−3 Gsum gamma_mu C P_(−chi).

Proof: sum the c coefficient of §2 against the
current J row; for each r<t this gives
−(gamma_r−gamma_t) C P_chi J_(mu;rt)^T
when J here is the ordered triple without factor2.
C times the transpose of the J1 triple is the J2
triple times C, and conversely; the original
projector becomes P_(−chi) after the odd triple.
The two sums follow from
(gamma_r−gamma_t)gamma_r gamma_t=gamma_r+gamma_t,
and commuting gamma_mu through that one-vector
difference. In particular
sum_{r<t}(gamma_r−gamma_t)gamma_mu gamma_r gamma_t
=−gamma_mu Gsum−2I4, with every ordered-pair
factor already included.

The exact coefficients of the four raw R_nu channels
are respectively

    D1_(mu,nu)=−(1/2) [
        (4 delta_mu,nu I4−gamma_nu gamma_mu)Gsum
        +2 gamma_nu−2 gamma_mu] C gammaFive,
    D2_(mu,nu)= (1/2)(gamma_nu Gsum+2 I4)
                              gamma_mu C gammaFive.

This follows by projecting onto K_nu of §2. In
the same matrix order the projection becomes
−(1/2) sum_{r<t}(gamma_r−gamma_t) gamma_nu
J_other_(mu;rt) C gammaFive, since
bar K_nu=−gamma_nu C gammaFive. Commute gamma_nu
and then gamma_mu through the one-vector
difference, keeping the original odd order.
The companion exact checker verifies all 96
simple strength projections, all current scalar
and axial projections for both gamma orderings,
the closed formulas and all 18 symbolic
left/final-inverse Pauli slopes.

The flat scalar contact term of a bare common
linear combination z J1+y J2 has constant part
6[(z+3y) gamma_mu Gsum+(2z−6y)I4]C after expressing
raw bilinears in the centered target basis.
For this contact component to vanish identically
for all mu by adjusting only z,y, both coefficients
must vanish, since gamma_mu Gsum has off-diagonal
Clifford-bivector part. They force z=y=0.
This is a finite operator contact observation,
not a theorem about the signed integrated
physical Ward or vacuum energy. The other
channels, original shift term and physical
counterterms/mixing may cancel it. The direction
Gsum reflects the literal forward plaquette
orientation and is not a claimed rotationally
covariant continuum operator.

## 4. Clover contact is genuinely different

Use the actual signed based clover from
ACTUAL_FORWARD_CLOVER_DIFFERENCE. Denote its
four oriented plaquette coefficients by
a_{si,sj} and F_{si,sj} (the unweighted
orientation, so the clover averages si sj times
F). For the original positive stored turned
link mu=rho at x only the two first-link
plaquettes with si=+ occur, with their opposite
sj signs. For mu=sigma only the two final
inverse terms with sj=+ occur. Their exact
derivatives are

    linkSlope_rho,a C_b =
      1/4[(a_{++}−a_{+-}) delta_ab
              +sum_c eps_abc(F_{++}−F_{+-})_c],
    linkSlope_sigma,a C_b =
      1/4[−(a_{++}−a_{-+}) delta_ab
              +sum_c eps_abc(F_{++}−F_{-+})_c].

Other mu zero. This uses actual based
plaquettes and raw left-turn geometry;
the other two signed plaquettes at negative
rho or sigma do not contain that stored
positive link at x. At flat all a=1 and F=0
so the entire clover gauge contact is zero.
In weak fields a=1−chord(P)^2/2, so its
scalar contact is O(t²), epsilon term O(t).
The forward same-site gauge contact instead
has the order-one bilinear from §§1–3. Thus
an exact finite-strength equality of the
forward and clover contact operators is
false. In particular asymptotic equality
of their separated field correlations, if
proved, would not automatically imply
equality of their variation contacts. One
must control the actual normalized contact
mixing separately.

When applying the original Paper variation
to the clover as an *observable*, the
gluinoShift remains the literal FORWARD
strength in its definition: the term is
−beta/2 sum C_{rho,sigma}^a F_{ij}^a
(gamma_i gamma_j C)_(alpha,s), where only
the first strength is clover. At the weak
initial scale beta*t²=oneFlag grows; the
shift term cannot be discarded by an
argument that each separate raw F is
small. This is distinct from the scalar
classical SD residual multiplied by a
raw strength, which had an extra t
factor. A real physical current/contact
normalization has to match the actual
beta F F contractions, not just the
engineering order of bare fields.

## 5. Root-fixed anchored-color source and actual normalization

For the addressed raw turnLink at a physical
gluino site choose the local tree root at
that fineSite x=2x+1, so t(root)=1 and
omega(root)=0. For a retained physical
gluino site embedded through the original
odd ratio L, the gauge-grid embedding of
2x+1 is L(2x+1)=2(Lx+(L−1)/2)+1: it is
the native centered fine gluino site.
This matches Paper.Index.node_is and the
actual centered ratio, not an odd
half-grid translation of an arbitrary
fermion insertion. The actual native
direction representing the literal arc
is the pushforward by the exact Paper.Index.toE
group homomorphism of arc(a,t); its
fundamental matrix derivative is i sigma_a.
Keep that basis conversion and no
unverified normalization of the native
color basis.

The actual turnField has a single open
adjoint index at the root. Its covariance
under gauge transformations follows from
the raw field substitution, as in
ACTUAL_THREE_STRENGTH_BREAKING and
ACTUAL_GAUGE_MARK. With g(root)=1 this
open component is unchanged, provided all
other marks are genuine gauge-invariant
or correctly transported with their
actual endpoints. Thus the root-fixed
gauge correction Y−X in
ACTUAL_LOCAL_PROJECTED_SD acts zero on
this anchored component (after actual
depot relabel/integration). The same
applies to a weak retained test whose
only open color is that root. Otherwise
its extra gauge/contact action must be
kept. This yields the exact weak
root-anchored scalar SD receiver for one
such gauge-force variation, not a claim
of individual frozen-tag covariance or
simultaneous arbitrary open color
endpoint invariance. For a summed
supersymmetry gauge variation keep the
literal turnField product on the right.

If actual external Z satisfies RowsRead
from the earlier six-channel criterion,
the same finite contact formula for the
physical renormalized current uses the
actual row coefficients zz_alpha,yy_alpha
(including the source −i time phase),
multiplying current-output columns alpha
of the displayed C1,C2,D1,D2. They are
unchanged when differentiating the gauge
coordinates at the selected mesh/coupling.
With diagonal chiral bilinear normalization
B^R_chi=Z_B,chi B_chi, the bilinear
coefficient accompanying B^R is divided by
Z_B,chi; its explicit raw constant 6
is multiplied by the original current
coefficient, not divided as though
it were the centered field. If Z_B or
strength rows mix other operators the
actual corresponding matrices and
contact terms are retained. Any
normalization q of the local supersymmetry
variation multiplies these exact
finite coefficients. The site delta of
a same-site contact and the a^4 factors
in physical field smearing are separate,
as in ACTUAL_FINITE_RENORMALIZATION.
Do not identify this external Z with
the native onsite RG scaleZ.

On the actual initial dominant local
scalar receiver proved in
ACTUAL_LOCAL_PROJECTED_SD the bare
a0−1 contact remainder is O(t²) and
the epsilon piece O(t), with original
coefficient costs in Gall.Yep and
same goodShare denominator. The local
crop/flux and flag failures have the
same true exponential majorant.
The leading order-one gauge contact
and actual beta F F shift contraction,
the axial/color channels and their
physical normalization remain
substantive. No finite bare contact
projection, even exact, proves the
interacting continuum Ward transformation
or removes anomaly/current mixing.
