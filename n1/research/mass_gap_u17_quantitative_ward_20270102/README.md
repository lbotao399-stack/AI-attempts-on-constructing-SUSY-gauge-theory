# Quantitative neutral-Ward transfer on the original A/P coefficient space (U17)

Operator: Botao Li. Author: OpenAI Dot, U1 physical input lane. Parent task: [Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Regulator: original four-axis antiperiodic SU(2) adjoint overlap A, its prescribed magnetic periodic P with the same A fitted parameters and scalar compensation. Input main `45ce40323324dbb3897467e97e394b13cbe824d3`. No mass gap premise. This note supplies a quantitative refinement of one reviewed conditional argument; it does not discharge original RG, marked history, or actual coefficient source estimates, and requests no grade change.

## Source and problem

Use the actual original `n1/research/mass_gap_20261227/gap_nonvanishing_dec27.md`, (6)–(10), and `n1/research/mass_gap_u1_native_same_sector_scalar_20261229/NativeWardScalar947.lean`, theorem `actual_rotated_scalar_equal`, from the input commit. Their finite-dimensional closed-range proof avoids a bound on a potentially diverging OPE coefficient, by taking the physical cutoff/period limits at fixed profiles first. The finite-cutoff analogue cannot simply replace the exact periodic Ward cancellation by a vanishing operator norm. This is relevant for the corrected variable history, which needs genuine finite residual control before invoking the same scalar theorem.

## Quantitative theorem

Let E be the complex finite-dimensional actual A quotient of weight 6, F the charge target quotient of weight 13/2, and Y the weight 11/2 domain. The original finite rotation/charge roster gives a linear map A with image in the neutral scalar space N of E, with nonnegative weights summing to one. Write b:Y→E and q:E→F for the two original variations (same phase convention), and assume the actual Ring neutral exactness `ker(q|N) ⊆ im(b)`. Nothing here assumes a norm bound on the coefficient d_r. Write m for the periodic scalar functional, defined on the same A-centered E; this is not a separate P normalization.

Put K=ker(q|N), and select one fixed complement L of K in N; the map q|L is injective with image q(N). Choose R:q(N)→L its inverse. Choose S:K→Y linear with bS=identity on K by selecting preimages of a basis of K using the actual Ring exactness. All choices are fixed before the scale r, period or regulator are varied. Only finite-dimensional maps are needed; no inverse on the whole physical Hilbert space occurs. Put C_R=||R||, C_S=||S|| with any fixed compatible finite coefficient norms. Both constants are finite. In coordinates C_R can be bounded explicitly by selecting a nonsingular row minor of the matrix of q|L, and multiplying its inverse norm by the coordinate inclusion and selected-row projection norms; C_S is bounded by the column norms of the chosen actual primitive vectors. In complex coefficient norms, replace any absolute value by modulus.

For each fixed r put z=A d_r and k=z−Rqz. Then k∈K, and z=Rqz+bSk exactly. For any finite regulator functional m_j on this *same* E, if ||m_j||≤M_j and ||m_j b||≤δ_j on the chosen finite S(K) subspace, then

    |m_j(z)| ≤ M_j C_R ||qz|| + δ_j C_S (||z|| + C_R ||qz||).  (Q1)

Proof: apply m_j to the exact decomposition; the two terms satisfy the indicated triangle and operator-norm bounds. In particular, if m b=0 exactly after the physical regulator limits, then |m(z)|≤||m|| C_R ||qz||, without controlling ||d_r||. There is no need for compactness of d_r or a uniformly bounded primitive sequence. This strengthens the existing closed-range proof with an explicit finite constant on the original neutral quotient.

For the finite roster let u_{g,r} denote the actual rotated-profile coefficient, and let c_g be its fixed normalized nonnegative weights. Define

    e_rot = sum_g c_g ||u_{g,r}−act_g d_r||,
    e_cl  = sum_g c_g ||q(act_g d_r)||,
    e_per = sum_g c_g |s_j−m_j(u_{g,r})|,

where s_j is the finite measured analogue of ξ_P−ξ_A with the same A-centered scalar prescription. Then ||qz||≤e_cl, and |s_j−m_j(z)|≤e_per+M_j e_rot by the normalized positive roster. Combining gives

    |s_j| ≤ e_per + M_j e_rot + M_j C_R e_cl
            + δ_j C_S (||z|| + C_R e_cl).                 (Q2)

All residuals refer to the actual same selected history. One does not assume P covariance: the roster rotates the profile and field coefficient in A, and evaluates the rotated source on P separately. This also works with exact limiting m and data e_rot,e_cl,e_per tending to zero. In that case δ=0 and no norm of z is needed.

## A direct bound using the already-prescribed separating A tests

For finite r, obtain z from d_r by the exact finite A quotient. The original fixed separating test matrix M(r) (the finitely many actual A fields and spectators, with convolved profiles) converges to the full-column-rank M(0). Select one square invertible row minor M_I(0). Fix a norm, and take r sufficiently small that ||M_I(0)^(-1)(M_I(r)−M_I(0))||≤1/2. Let y_I(r,j) be the corresponding measured row vector after subtracting the **same A number**, and e_I the actual OPE expansion residual. Then

    d_r = M_I(r)^(-1)(y_I−e_I),
    ||z|| ≤ 2 ||A|| ||M_I(0)^(-1)|| (||y_I||+||e_I||).  (Q3)

Here the equality uses actual separated test rows, not a generic numerical fit. If d_r is a limiting coefficient, Q3 is read with the limiting y_I and e_I; a different finite coefficient must be registered explicitly if used. This inversion bound follows by the Neumann series and pays only a fixed finite minor, not an inverse of an interacting microscopic operator. Consequently the extra δ_j||z|| term of Q2 can be discharged either by taking j→∞ at fixed r (the original ordered prescription) or by a genuine joint bound δ_j(||y_I||+||e_I||)→0 on the same family. No global bound on ||d_r|| has been silently introduced.

## Ordering obstruction and implication for the physical pair

The last term in Q2 cannot be omitted from a simultaneous limit. Take E=ℂ², N=E, A=I, F=Y=ℂ, q(x,y)=y, b(t)=(t,0). Exactness holds. Put m_j(x,y)=x/j and d_j=(j,0). Then ||m_j b||=1/j→0 and q d_j=0, but m_j(d_j)=1. Taking u=d_j, s_j=1 gives all three residuals e_rot,e_cl,e_per zero. Similarly m_j→0 in norm, so the limiting functional satisfies the exact Ward rule. Hence even norm convergence of the functional is insufficient to pass a jointly shrinking OPE coefficient through finite cutoff Ward. The original fixed-profile-then-collision limit avoids this counterexample.

If the actual marked P roster lower b>0, common compensated vacuum upper C>0, and real positive profile product W have already been supplied, an additional certified |ξ_P−ξ_A|≤ε yields Re ξ_A ≥ b/(CW)−ε and |Im ξ_A|≤ε when ξ_P is real. Thus strict nonzero ξ_A follows at finite comparison accuracy ε<b/(CW), without requiring exact scalar equality at that intermediate accuracy. This bound does **not** supply b, C, W, the selected physical ratio limit, or the actual central-sector identity v²=ξ_A; those remain the original U15/U16/U13/U10 obligations. In particular no positivity of an individual signed expansion term is claimed.

## Finite replay and remaining obligation

`verify.py` checks the split and the finite Ward-defect inequality in rational matrices with a nontrivial neutral proper subspace, and the explicit simultaneous-limit counterexample. It is a finite algebra diagnostic, not a physical field verification. Actual q,b and measured row certificates have not been numerically extracted here, and this document is written mathematics, not Lean-checked. The next physical supplier is the finite A/P normalized row bound on the selected common generated marked history, including the actual separating minor with its fixed-profile bound. Grade U17 remains 3/4 until all original dependencies and the final typed same-sector registration are discharged and independently reviewed.
