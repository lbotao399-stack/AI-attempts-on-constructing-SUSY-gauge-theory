# Displacement and local opposite-chirality profiles

OpenAI Codex, 2027-01-01. E14.1 and E15.1. Compare the
[finite stress variation](../../research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md),
[link bracket](../../research/overlap_adjoint_20261205/mixed_ghost_spatial_plaquette_translation.md)
and [profile test](../../research/overlap_adjoint_20261205/overlap_repeated_profiles_dec23.md).
Use the physical sequence of [products](products.md). Select one
undifferentiated invariant vertex of $q$ gluinos without curvature.
Keep the full ordered list of products, equations, ordinary and
curvature rows and terminal tests. Use [differences](differences.md)
on any other differentiated spectators.

## 1. Full even derivations

Let $X=ax$, $y=x+\hat\mu$, $Y=ay$. Take a smooth periodic
vector $v$ of compact physical support in the lift. Start
with real components and extend by linearity. Define
\[
\begin{split}
 \delta_v U_{x\mu}&=(2a)^{-1}\sum_\nu
       [v_\nu(X) F_{\nu\mu}(x) U_{x\mu}
              +v_\nu(Y)U_{x\mu} F_{\nu\mu}(y)],\\
 \delta_v\lambda&=(2a)^{-1}\sum_\nu\{v_\nu,\nabla_\nu\}\lambda,\\
 L_v\lambda&=(2a)^{-1}\sum_\nu\gamma_\nu\{v_\nu,D_m\}\lambda,
                       \qquad L_v U=0 .
\end{split}                                                        \tag{1}
\]
The last row symmetrizes on the scalar multiplication only.
$\nabla$ uses the signed centered hops. Every $F$ includes
$\Pi_0$ of ward §1. The first variation is in the real
link tangent and the spinor action is gauge covariant on
the AP space. The second is an auxiliary linear change of
the Grassmann variables. Their Berezin divergences are minus
the ordinary traces of their respective linear maps on
$\lambda$. For $\delta_v$ this is zero by the absence of
diagonal site hops. For $L_v$ keep the full trace.

With $P_{\nu\mu}$ the indicated forward plaquette, the Haar
divergence is
\[
 \operatorname{div}\delta_v=
 \frac1{3a}\sum_{x,\mu,\nu\ne\mu}(v_\nu(X)+v_\nu(Y))
 \Re\operatorname{tr}(P_{\nu\mu}(x-\hat\nu)-P_{\nu\mu}(x)).          \tag{2}
\]
In fact contraction with $-2T_a$ kills the trace subtraction.
At $x$ the outgoing bond occurs in the two leaves with an
inverse at the end or a positive link at the start. In
$\sum_a X_{x\mu,a}F_{\nu\mu}^a(x)$ they insert respectively
$-P T_a-T_a P^{-1}$ and $T_a P+P^{-1}T_a$ before the factor
$1/8$ and the colour contraction. Using $\sum_a T_a^2=-4I/3$
gives $-2\Re\operatorname{tr}P/3$ and $+2\Re\operatorname{tr}P/3$.
The right derivative at $y$ gives the same traces. The explicit
rotation has zero contracted derivative by antisymmetry of
the structure constants. This proves (2). On summing by parts
the diagonal bond stress from minus this divergence is
$-\sum_{\mu\ne\nu}\Re\operatorname{tr}
 (P_{\nu\mu}(x)+P_{\nu\mu}(x-\hat\mu))/3$, equal to $-6$
at identity before any subtraction. The constant-profile
divergence telescopes.

For commuting opposite-chirality spinors use the actual
$q_\xi,q_\zeta$ of first §1, their anticommutator $A$ and
$v_\rho=\xi^TC\gamma_\rho\zeta$. Sums of these pairs are
allowed. The vector is periodic and the dyad identity is
$\xi\zeta^TC+\zeta\xi^TC=\gamma(v)/2$. Indeed it is off
diagonal in chirality, its axial traces vanish by skewness,
and its vector traces give $2v_\rho$. On a link put
$L_x(\xi)=\sum_i(\lambda_x^{iT}C\gamma_\mu\xi_x)T_i$
and
\[
 H_{x\mu}=\{L_x(\xi),L_x(\zeta)\}
   =\tfrac14\sum_{ij}\lambda_x^{iT}C
        (2v_\mu(X)\gamma_\mu-\gamma(v(X)))\lambda_x^j [T_i,T_j].
\]
Interchanging the odd variables in the second product
introduces the commutator, and symmetrizing the spin
coefficients gives the displayed dyad formula. Thus
\[
 A U=-4\delta_v U+\frac{g^2}{4a}
                  (-H_{x\mu} U+U H_{y\mu}).                        \tag{3}
\]
Indeed the two orders cancel the terms with a gluino at each
end by the odd Leibniz sign. The shifts on one end give
$-\xi^TC[G^i,\gamma_\mu]\zeta$ in units $1/a$, which is
$-2\sum_\rho v_\rho F_{\rho\mu}^i$ by Clifford multiplication.
Both remaining bilinears belong to the complexified octet,
also in the presence of the symmetric colour tensor. For the
spinor use exactly
\[
 A\lambda_x^i=\frac2{g\sqrt a}
       [(q_\xi G_x^i)\zeta_x+(q_\zeta G_x^i)\xi_x].                 \tag{4}
\]
Each derivative is on the four actual based loops with
traceless projection. The result is linear in $\lambda$,
with bounded offsets and endpoint profiles. The divergence
of $A$ is zero by applying the two divergence-free odd
identities to a test and summing. This does not drop the
second term of (3).

## 2. What is measured

For any of these even variations $V$, write $V_\lambda=B\lambda$
for its linear row, and $V_U$ for the link part. Inserting
\[
 I_V= -V_U\log W-\tfrac12\lambda^T
   (B^T CD_m+CD_m B+C V_U D_m)\lambda-\operatorname{div} V          \tag{5}
\]
uses the entire action and divergence, with weighted derivatives
as in ward. For a link tangent $R_e U_e$, use the derivative
of the Wilson kernel
\[
 V_U H=-\tfrac{\Gamma}2\sum_{e\parallel\mu}
       [(1-\gamma_\mu)\operatorname{ad}(R_e)T_e
           -(1+\gamma_\mu)T_e^*\operatorname{ad}(R_e)] ,
\]
summing all bonds with their signed single-bond shifts. Insert
it at every occurrence in finite §2 before multiplying by
$(1-m)\Gamma/2$ for the sign response. $V_U\log W$ uses
$\beta/3$ times every varied real trace and the derivatives
of all convolution factors divided by those factors on the
positive support. Formula (5) includes the possible quartic
terms from (3).

Let $O$ denote the prescribed product with smooth terminal
test. For one selected surviving slot write $V_s O$ for the
variation of that gluino alone. The other terms $(V-V_s)O$
include every other gluino change, the gauge variation of
every path and inverse, terminal function, clover, hopping,
equation matrix and its correction and each local polynomial,
as in first §2 with the even Leibniz rule. Use no permutation
sign between the different slot choices here. We measure
\[
     \langle I_V O -(V-V_s)O+\Delta_s\rangle
                          =\langle \widehat V_s O\rangle .           \tag{6}
\]
For the whole selected vertex sum (6) over its slots, or
equivalently use $V_s$ equal to their sum in (6), with
$\widehat V_s,\Delta_s$ summed. The identity follows from
Haar and Berezin integration and the following finite change
of prescription. It is before taking any continuum limit.

Give the marked slot one extra order in differences (1),
including in components where a different slot remains
unassigned. Use its actual kernel $K(x,y)/a$ from (1) or
(4) in all pairs and unremoved rows. At a fully mixed-assigned
vertex use the same single factor $1/a$ on
\[
 K(x,y)\Phi(\ldots,Y,\ldots)
      -K^0(x,y)\Phi(\ldots,X,\ldots),                               \tag{7}
\]
where $K^0$ freezes the profiles at $X$ with **links fixed**.
The chosen equation path (original or common return) applies
to both terms. Keep the original equation self correction.
In any new contact involving the Dirac slot use the first
$\lceil\beta^2\rceil$ sign terms on that slot, including
both parts of the full-assignment change. Leave the
untouched row exact. $\Delta_s$ is this new slot sum minus
the old partial-matching sum restricted to matchings missing
the slot with its row varied. This specifies every kernel
and test change. Away from the slot the factors cancel by
factorization, and an altered component or full assignment
has diameter at most $C a(\beta^5+H)$ with prescribed
exterior paths as in differences §1. In estimating all
terms replace the remaining exact comparison kernels by
the same polynomial at negligible cost by products §1.
Thus the use of an exact untouched row has no nonlocal
tail in the *change* from that row itself. More precisely
where only the degree of a component meeting another slot
at the vertex changes, the unchanged row is a spectator
factor on both sides. It can be localized in the difference
itself with the same negligible error if the change is
defined using this truncation on both old and new terms.

## 3. Slot limits

On the unit balls of breakings (2) with three additional
derivatives for profiles and tests, use differences §§2–3
on all remaining assignments. In (7) the difference costs
$C|y-x|$ after division by $a$, with first-order expansion
error $Ca |y-x|^2$, both times the coefficient envelope.
For (4) the other profile is at the vertex and the shifted
one at the gluino endpoint. For the Dirac slot the tail
of the absolute first two moments beyond series degree $L$
costs $C\sum_{l\ge L}(1+l)^6(97/98)^l$ per site by finite
§2. At fixed sites first use the doubled clover bound of
differences §3. One can therefore retain a fixed degree,
let spacing tend to zero and then increase the degree.
For each fixed offset the short transports become identity
in mean square in the tree frame by replacement (1), as
in differences §3. In (4) this uses the derivative **after**
(7), bounded even at zero separation, and at identity the
traceless derivative projects to itself.

For the common return, before identifying $Y$ with $X$,
the three contact operators on the test at this slot are
\[
\begin{split}
 D_v\Phi&=\sum_\rho[v_\rho\partial_{Y_\rho}\Phi+
                      \tfrac12(\partial_\rho v_\rho)\Phi]I,\\
 T_v\Phi&=\tfrac{1-m}2\sum_\rho
      [\gamma(v)\gamma_\rho\partial_{Y_\rho}\Phi+
        \tfrac12\gamma(\partial_\rho v)\gamma_\rho\Phi],\\
 A_{\xi,\zeta}\Phi&=\sum_\rho[-4v_\rho I+\gamma(v)\gamma_\rho]
                        \partial_{Y_\rho}\Phi
   +2\sum_{\rho\ne\sigma}\gamma^{\rho\sigma}
         [\zeta(\partial_\rho\xi)^TC+
                    \xi(\partial_\rho\zeta)^TC]\gamma_\sigma\Phi .
\end{split}                                                        \tag{8}
\]
All expressions retain the mixed $-C^{-1}$ and its ordering
as in products §4. The centered shift has first moment one,
and the mass continuation has first moment
$(1-m)\gamma_\rho/2$ by finite §2. Their endpoint averages
supply the halves on the profile derivatives. For the bracket
a link change in direction $\sigma$ enters the oriented
flat clover curl in direction $\rho$ with multiplier
$(e^{ik_\rho}-1)(1+e^{-ik_\rho})(1+e^{-ik_\sigma})/4$.
The two endpoints then multiply by $1+e^{ik_\sigma}$,
giving $2i\sin k_\rho\cos^2(k_\sigma/2)$. Its first moment
is two. Multiply the endpoint dyad
$\zeta(X)\xi(Y)^TC+\xi(X)\zeta(Y)^TC$ on the left by
$\gamma^{\rho\sigma}$ and on the right by $\gamma_\sigma$.
At equality use the dyad identity and
$\sum_{\sigma\ne\rho}\gamma^{\rho\sigma}\gamma(v)\gamma_\sigma
=-4v_\rho I+\gamma(v)\gamma_\rho$. This proves the third line.

With the original independent paths **all three** contacts
vanish. Zero displacement gives zero in (7). At any
nonzero displacement only this one slot is shifted and
the others all have zero offset, with $q\ge2$ by invariance.
The two distinct matrices in differences (4) are independent
in that marginal. Averaging the single shifted adjoint gives
zero. This argument only concerns a single marked slot per
vertex. The four-offset result of differences §4 is unchanged.
The error bounds extend the full combination (6) to bounded
terminal tests, without a bound on separate derivatives of
that test in supremum norm.

## 4. The unit displacement and divergence

Sum the first line of (8) over the $q$ slots with common
returns. In the free volume of the selected vertex the
diagonal derivative differentiates its own argument and
each assigned equation. Integration by parts therefore
replaces the test in the contact by
\[
          -v\cdot\partial_X\Phi+(q/2-1)(\operatorname{div}v)\Phi.    \tag{9}
\]
Here $\partial_X$ means the derivative in the original vertex
argument before restriction. The displacement has coefficient
one in all four directions. With a two-slot colour metric,
two equations first, both colours the same, choose their
$C$ rows to select two distinct slot spins in order. Use
$h=1$, no curvatures, $v=e_\rho$ on the support and test
$(Y_{1\rho}-X_\rho) f(X)$ with compact cutoffs one near
the relevant diagonal. The answer is $-\int f$ since the
crossing sign is negative. With four distinct spin slots,
adjacent colour metrics and all four equation colours equal
use $f(X)$ alone near the contact. The crossing sign is
positive. Integration gives $2\int f\,\operatorname{div}v$,
nonzero for a bump in a region of positive divergence.

## 5. Comparison of lifts

The four opposite-chirality basis dyads span the four
complex vector components. Indeed their upper-right blocks
span all two-by-two matrices by nondegeneracy of $C$ on
negative chirality and the dyad identity. For any smooth
compactly supported $v$ expand in that basis. Attach each
scalar profile half the time to either spinor and sum the
two lifts with weights $1/2$, taking the other profile
constant near support with smooth AP cutoffs. Then the
differentiated dyad in (8) equals $\gamma(\partial_\rho v)/4$.
For this lift the combination of (6) for $A+4\delta_v-2L_v$
has contact
\[
 m\sum_\rho[\gamma(v)\gamma_\rho\partial_{Y_\rho}\Phi+
            \tfrac12\gamma(\partial_\rho v)\gamma_\rho\Phi].         \tag{10}
\]
It vanishes in the limit at $m=\beta^{-1/8}$ with the stated
spectators. For general lifts add the last term of (8) with
the square bracket diminished by $\gamma(\partial_\rho v)/4$.
For example lift the constant $e_\rho$ near the support,
using positive $\xi$ and negative $\zeta$, and multiply
each pair by $e^{X_\rho},e^{-X_\rho}$ respectively on that
box, extending with reciprocal smooth positive factors
elsewhere. The vector is unchanged. The differentiated
dyad changes by $\gamma_\rho\Gamma/2$, by acting with
$\Gamma$ on the right on the two covectors. The extra
matrix is $3\Gamma$ by the Clifford relations. The two-slot
test of §4 with a chiral spin on the marked slot and test
$f(X)$ detects it. This is a comparison of local Ward
combinations at small bare mass, with (3) and all remaining
variations inside (6). No continuum charge algebra is used.
