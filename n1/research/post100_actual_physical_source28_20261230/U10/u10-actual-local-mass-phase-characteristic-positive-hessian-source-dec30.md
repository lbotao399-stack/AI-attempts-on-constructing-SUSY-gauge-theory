# Actual local axial mass phases: a positive characteristic law and Hessian

Source-only, no gate/score. Use exact #1611 Source §1(1)–(3), §3 (blob 74fb77bf805a2f4a52abec18c636b0a808baaa30), original Square/Norm/Retained cited there and the local doubled chiral mass matrix identity in the previous source note f92fd183. Work on the admitted finite microscopic gauge law, at the SAME real 0<m<1 and primitive unscaled source. No inference at m=0.

## 1. Literal positive subset law

Fix a configuration U. In the original paired microscopic coordinates, each line ell has two slots and sign sigma_ell, with actual signed pair Z_ell=sigma_ell X_ell,1 X_ell,2. For a real site function f and its scalar multiplication matrix F, set A_theta=m exp(i theta F Gamma), where this theta is the phase per SIGNED pair (not twice that phase). The literal occupied mass factor is the product of 1+m exp(i theta sigma_ell f(x_ell)) Z_ell. Let P(S) be the actual signed complete coefficient on the appended microscopic subset S of the original massless ket. Source §3 establishes P(S)>=0 by Square for every such S, including kernel-saturated strata: no division by the original massless empty reading. Source §1(2) gives the strictly positive massive empty reading p_m on admitted U, so

p_A(theta)/p_m = sum_S pi_U(S) exp(i theta Q_F(S)),
pi_U(S)=m^|S| P(S)/p_m, Q_F(S)=sum_{ell in S} sigma_ell f(x_ell).

This is the characteristic function of a genuine conditional finite probability law; sum pi_U=1 by the literal same polynomial. Integrate with d omega_m = p_m d mu/Z_m, using the same physical bare gauge and (when retained) auxiliary probability histories, to get the corresponding normalized physical characteristic law. This integration includes the true numerical mass pressure, not just the compensated retained activity. Physical source scaling sqrt(1-m) is not used in the empty reading.

The same pointwise algebra works for any real symmetric spin-blind F, diagonalized by real orthogonal color-site coordinates at each fixed U; it commutes Gamma and the paired real structure. This is a change of basis of the real base mI, not a change of vacuum weight. In particular F_B=B^T B for a real spin-blind actual observation B follows by diagonalizing the color-site Gram and using Source §3 arbitrary paired rows, then the full product over an orthonormal basis. For gauge/history-dependent F this defines a fixed-history auxiliary direction, not a claim that the original local physical analytic source theorem covers it. The full local site f profile is the actual original mass insertion direction, though its quantitative pressure bound has to be established at the same physical normalization.

## 2. Exact conditional and total Hessians

Let T=(1-D)D_m^-1, with T^*=Gamma T Gamma, T normal and T+T^*=2m T^*T. The same fixed finite Pfaffian near positive m has log derivative half the determinant derivative of D+(1-D)A. No branch choice away from a neighborhood of zero is needed. With T_A=[D+(1-D)A]^-1(1-D), the derivative is tr(T_A dot A)/2 and dot T_A=-T_A dot A T_A. Since dot A=i m F Gamma and ddot A=-m F^2,

d log p_A/d theta|0 = i m b_F/2, b_F=tr(T F Gamma) real,
d² log p_A/d theta²|0 = (m²/2) tr(T F Gamma T F Gamma) -(m/2) tr(T F²).
 
F commutes Gamma, so first trace = tr(T F T^* F), real by taking adjoint and cyclicity. Second trace is real since Gamma conjugates T to T^*; equals m tr(T^*T F²). Normality and the full HS expansion give

||[F,T]||_HS² = 2 tr(T^*T F²)-2 tr(T F T^* F).

Consequently E(Q_F|U)=m b_F/2 and Var(Q_F|U)=m²||[F,T]||_HS²/4 EXACTLY. The same identities hold in a fixed auxiliary conditional history when F depends on that history, with the corresponding base real law. Finite polynomial integrations and the real m inverse bound justify differentiating at each finite cutoff. In particular for real local f the total physical Hessian H(F)=-d² log Z(A_theta)/d theta²|0 is

H(F)= (m²/4) [ E_m ||[F,T]||_HS² + Var_m(b_F) ] >= 0.

For F=I the conditional variance is zero, and the original global axial trace identity gives m b_I=nu. Thus Q_I=nu/2 with this theta convention; the original massless complete coefficient need not be nonzero. This is not a claim about the conventional theta angle. A phase 2 theta multiplies the Hessian by four. Directional Hessians also hold for real combinations of symmetric spinblind F,G (commutation of F with G is not necessary for a single direction), and yield a positive quadratic form by polarization, even if one is a fixed-law gauge-dependent observation direction.

## 3. Consequence for the actual screened diagonal term, remaining source

For actual real spinblind B, b_B=tr(Gamma_s B T B^T)=b_{F_B}, so

|Cov_m(b_B,b_F)| <= 4/m² sqrt(H(F_B) H(F)).

This is a positive control route for the exact local screened derivative identity of f0165550: -d E_A b_B/d epsilon at A=mI+epsilon F Gamma equals E_m||F^(1/2) T B^T||_HS² - Cov_m(b_B,b_F)/2 for F>=0; it is not permissible to discard the covariance. Here a nonlocal F_B must use the auxiliary phase polynomial defined above, not assume an original physical local mass profile estimate. The bound requires actual total physical phase curvatures with correct units; parity only kills first means. A compensated pressure identity log Z(A)=b_N(A)+log Z_ret(A) must retain b_N(A) in H. No assertion that b_N is phase-independent and no total Hessian bound from complete-line positivity alone. The newly isolated nonnegative variance is on the actual one normalizer, not an independent replica or a distinct phase fit. This exact source identity does not complete U07/U09/U10/U12, any interacting Short detector, or a phase pressure bound.
