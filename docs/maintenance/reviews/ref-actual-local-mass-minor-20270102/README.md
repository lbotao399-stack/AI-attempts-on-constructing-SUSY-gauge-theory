# Local positive auxiliary mass majorant for all actual ordered physical minors

Exact finite inequality on the literal #1639 massless target, the
same selected smooth physical scalar and same vacuum denominator.
It has no coefficient factor growing with the entire lattice
dimension. It reduces genuinely marked rare control to a positive
local auxiliary mass-insertion numerator. It does not supply that
normalized mass ratio or a construction score.

## 1. Actual matrix structure and strictly accretive local perturbations

On the support of the new fixed smooth c the actual fermion links
are Regular by Paper.Step03. Put D=Paper.overlap cut (fermionLinks U),
C=onSpin chargeConj and R=onSpin realForm. Exact original
Paper.Positivity.overlap_form gives D=(1+V)/2 for a unitary V,
hence Re<x,Dx> >=0 for every vector x and ||D||<=1. Original
Paper.Symmetry.overlap_transpose and overlap_conj give

    D^T C=C D,       R conjugate(D)=D R,
    C^T=-C,  C real unitary,  R real unitary,  C R^T=R^T C.

Both C and R preserve every paired spin/color subspace in the
actual Paper.pairs: at each site/color the upper two and the
lower two spins. The lower C pair uses order (3,2); the realForm
lower block has the opposite sign from C. They still commute.
In particular the orthogonal coordinate projection P_S onto
any UNION S of these complete canonical pairs commutes with
both matrices and transpose/conjugation. For one marked site
one may choose all twelve slots (six pairs); for a fixed raw
monomial it suffices to include the canonical partners of
the actual marked slots. Do not truncate one member of a pair
when defining S.

Define the oriented standard Pfaffian
p(A)=Pf(C A)/Pf(C), for matrices A with the indicated
C-transpose symmetry. It is the true raw Gaussian top
coefficient divided by massIntegral for A=D, and extends as
the same polynomial to additive local source matrices; no
extra normalization depends on U or S. Let epsilon>0 and
D_e=D+epsilon I. The matrix D_e is strictly accretive, and
inherits all the above symmetries. The same holds for
D_e+m P_S for real m>=0. More generally every strictly
accretive A with the two displayed C,R symmetries has p(A)>0:
* (C A) is skew. The fixed realForm relation gives
  conjugate(C A)=R^T (C A) R and det R=1 (each block has
  determinant one). The Pfaffian congruence yields real p(A).
* the convex line A_t=(1-t)A+t I is strictly accretive
  and preserves both symmetries, hence invertible at every t.
  The algebraic skew determinant identity gives p(A_t)^2=det A_t,
  so p(A_t) never vanishes. Since p(I)=1, its sign is
  positive at t=0.
Continuity gives nonnegative p(D+m P_S) also when epsilon
tends to zero, including index/nonindex zero modes. No
normality of A or of an intermediate Schur complement is
assumed. The standard Pfaffian identity is the polynomial
identity for all complex skew matrices; its use here is
not restricted to the normal matrices in some target lemmas.

## 2. Uniform local comparison for an arbitrary complex skew source

Let T be the complement of S, d=number of slots in S
(even). Let J be a complex skew matrix supported on SxS
with ||J||<=m, m>0, and set X=C^{-1} J, supported on SxS
and ||X||<=m. This may break the realForm or chirality;
only C X=J skew is required. The comparison matrix on the
right remains the same REAL positive auxiliary mass.

For epsilon>0 the principal D_e,TT is strictly accretive,
thus invertible (empty T handled by the empty determinant).
The Schur complement

    A = D_e,SS - D_e,ST (D_e,TT)^(-1) D_e,TS

is strictly accretive: for x≠0 set the full vector
v=(x,-(D_e,TT)^(-1)D_e,TS x); then D_e v=(A x,0) and
Re<x,A x>=Re<v,D_e v> >= epsilon ||v||² >= epsilon ||x||².
It also inherits C_S transpose and realForm R_S, since
these are block-diagonal and the inverse of D_e,TT
intertwines the same way. But for the comparison only
accretivity of A and positivity of the full reference
D_e+m P_S are needed.

The Schur block determinant identity on the exact same T
gives

  det(D_e+X)=det(D_e,TT) det(A+X_S),
  det(D_e+m P_S)=det(D_e,TT) det(A+m I_S).

Since Re<x,(A+mI)x> >=m||x||²,
||(A+mI)^(-1)||<=1/m. Also ||(A+mI)x||²
=||Ax||²+2m Re<x,Ax>+m²||x||²>=||Ax||². Thus
||A(A+mI)^(-1)||<=1; A commutes with its own shifted
resolvent. Consequently ||(A+mI)^(-1)(A+X_S)||<=2. Hence

    |det(A+X_S)|
     = |det(A+mI) det((A+mI)^(-1)(A+X_S))|
     <= 2^d |det(A+mI)|.

Taking absolute square roots using the standard Pfaffian
identity, and using positive real p(D_e+m P_S), yields

    |p(D_e+X)| <= 2^(d/2) p(D_e+m P_S).                  (1)

Although a Schur inverse was used at epsilon>0, the final
bound is polynomially continuous and epsilon is sent to zero
pointwise. Therefore

    |Pf(CD+J)/Pf(C)| <= 2^(d/2) p(D+m P_S)             (2)

holds without an inverse of the physical massless overlap or
a nonzero vacuum Pfaffian. The empty S case is the vacuum.
All support cost is d, not 12N^4. The sign on the right is
independent of an arbitrary Pfaffian phase convention because
of the common Pf(C).

## 3. Each actual local ordered raw minor is controlled

Consider a raw ordered word lambda_(i1)...lambda_(i2k) in
distinct component modes. If any repeats the exterior word
is zero; odd length vanishes. Pair the consecutive letters
in this original order, and define J(z) to have entries
+z_j at (i_(2j-1),i_(2j)) and -z_j at the transposed entry,
zero elsewhere. All these 2-mode blocks are disjoint and
||J(z)||=max_j |z_j|, even for complex z. The term
(1/2 lambda^T J lambda) is precisely sum_j z_j lambda_i
lambda_j with no 2 factor. The coefficient of prod z_j
in p(D+C^-1 J(z)) is exactly the ordered top Berezin
word divided by massIntegral, with the original order.
Indeed the exterior exponential factors into the original
Gaussian times these k commuting even factors
(1+z_j lambda_(2j-1) lambda_(2j)); no separate sign.

The polynomial in z is entire. Multivariable Cauchy on the
circles |z_j|=m and (2) give

  |B_U(lambda_i1 ... lambda_i2k)/massIntegral|
      <= 2^(d/2) m^(-k) p(D+m P_S).                    (3)

For the vacuum k=0 this same bound holds trivially. Use one
S containing all actually used sites in a fixed physical
word if it is a finite sum (including its -6 contact
constants). For coefficients h_I(U) supported there, the
pointwise bound is

  |B_U(F)/massIntegral|
      <= 2^(d/2) [sum_I |h_I(U)| m^(-|I|/2)]
              p(D+m P_S),                            (4)

summing even degrees only. An actual finite k-field marked
product lives on at most 12k slots if S is all of its
spin/color sites, even with gauge coefficient reads on a
larger hull. Its renormalization coefficients, actual
strengths and scalar masks belong in the bracket. For a
smeared sum each tuple carries its own S; no global support
union over all test-function positions or all plotted
paths is made. There is no assertion that (4) applies
with fixed d to an infinite nonlocal CAR source after
unbounded depth without the actual support/provenance
transfer.

## 4. Reduction of the actual normalized rare estimate

With the same normalized physical scalar w_rel as in the
local vacuum packet and the same original physical
partition Z_rel=int w_rel p(D)>0, define the auxiliary
positive numerator

    Z_S(m;E) = int 1_E w_rel p(D+mP_S) dHaar.

It is not a new fitted history; mP_S is solely an additive
mass INSERTION in the true original massless observable
source. For event E and bounded bracket L(F,m) in (4), one
now has the exact normalized estimate

    |expectation(F 1_E)| <= 2^(d/2) L(F,m)
                                    Z_S(m;E)/Z_rel.  (5)

No 1/Z_rel factor appears without a local mass numerator.
For m=1 the bracket is just the original l1 coefficients.
Even at a field with zero vacuum density, the local mass
numerator may be nonzero, so this is a true majorant over
all sectors, unlike the vacuum probability. The missing
estimate is uniform local Z_S(m;E)/Z_rel with the actual
event, marked degree, and same physical history. Neither
the global pressure bound nor the fixed-period compensated
lower alone gives such a comparison. At m depending on the
cutoff retain the m^(-k) factor. No physical mass gap or
new positive fitted mass is assumed.

## 5. Extra exact positivity: all canonical pair deletion coefficients

Write P_j for one complete actual canonical spin/colour pair,
and use local independent real additive masses t_j>=0.
The multiaffine polynomial p(D+sum t_j P_j) has nonnegative
coefficients. In the original Paper.pairs ordered basis
C is a direct sum of skew standard two-blocks (the two
lower spins were ordered deliberately). The coefficient of
prod_(j in J) t_j is the standard Pfaffian of the compression
(CD) to the complement of those exact full pairs, normalized
by the Pfaffian of C on that complement. This follows by
choosing the unique added skew entry once in every selected
pair; moving whole pairs past other slots is even and the
fixed normalized paired Pfaffian convention removes their
C entries. That complement compression of D is accretive
and preserves its restricted C,R; use the same strict
epsilon regularization and positivity argument of §1.
Thus every coefficient is nonnegative pointwise, including
at singular D.

On the actual index-divisible-by-four physical support the
coefficient of each single t_j is exactly p(D), not merely
nonnegative. A literal canonical pair p,q shares chirality;
the local sigma word has charge ±2, and the continuous
fiber_rotation or its quarter restriction forces its fiber
to vanish. The exact pair_average in Paper.Bilinear then
gives B_U(lambda_p lambda_q)=-C_{q p} B_U(1)=C_{p q}B_U(1).
In the additive mass form the coefficient is multiplied by
C_{p q}; this real entry in {±1} squares to one. Hence the
identity holds at all admitted fields including p(D)=0.
For a SINGLE pair the full polynomial is exactly
(1+t_j) p(D). For several pairs higher coefficients are
not fixed by this one-pair identity: they may include
neutral paired correlations or allowed nonzero index
sectors. In particular the linear part of a local mass
ratio is exactly number of pairs times the original vacuum;
the remaining degree>=2 same-law local responses are the actual
unpaid inputs. Positivity does not permit replacing these
by their vacuum values.

The finite diagnostic uses rational complex matrices with
the actual spin C/R conventions and an accretive D=(I+V)/2
from a unitary Cayley transform and singular blocks. It
checks (2) and Cauchy coefficients in exact arithmetic for
small matrices and the sign of paired deletion coefficients.
These computations are not a native Lean replay.
