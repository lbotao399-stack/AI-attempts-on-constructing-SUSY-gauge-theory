# R129 addendum: all-field compressed log Hessian via covariant form sandwich and the four-dimensional borderline trace

D06 Issue #300 / evidence PR #303; input 6dae6c35524a11a609d60122d2fede178a893c6c, original Wilson–Majorana only, human Renko6626; native Dot root and native Astra score-review lane co-derived this sharpening. Separate AI review of this co-derived result, not external human review. Frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2 unchanged. No Codex, full rotation recovery, tuned mass, score or G.

This strengthens the already independently checked all-field root_score129.md intermediate result. Use the same R78 Chebyshev compact density (compressed_gibbs_heatbath.md 69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2), full real mass profile and R87 lifted numerator upper comparison (actual_scalar_source_entropy.md ef917c7b875f30f4472b435d31505faea48424c1 §§1–5). For pressure prices use exactly R96 actual_sobolev_band.md 5080c733f72bee26304f6e6da128f2bc74f3f0b2 and actual_sobolev_r96_review.md 2bd23678a515f096c9ea632c9e8154470646583c §4. The companion lift_score129.md supplies the independent form method on the actual native **gapped lift**; the present all-field compressed density permits *zero* unlifted eigenvalues and is not that lift.

## 1. Full form bound for the regularized spectral multiplier on every unlifted field

Let H=gamma5 D_v, A=W+beta^-1 I, and L_d,f_d,w=w_d, epsilon=B/sqrt(d) in root_score129 §§1–2. Recall the all-field spectral subspace form estimate
```
 ||A^(1/2) P_s||² ≤ s+C/beta,  P_s=1_{[-s,s]}(H) .
```
It relies on ||D_v psi||≤s||psi|| only for psi in that spectral subspace of H, and M_v≥−c/beta. It holds on every real compact field and every |v|∞≤kappa/beta without divide by an inverse. The low bin Q_0=P_epsilon and dyadic bands Q_j=P_(2^j epsilon)−P_(2^(j-1)epsilon) partition the finite spectrum (choose final endpoint ≥B). Positivity of w(H) gives exactly
```
 A^(1/2) w(H) A^(1/2)
   = sum_j A^(1/2) Q_j w(H) Q_j A^(1/2).
```
For each bin, Q_j w(H) Q_j is in positive order ≤a_j Q_j, a_0=epsilon^-1 and a_j≤(2^(j-1) epsilon)^-1 thereafter. The term norm is at most a_j||A^(1/2) Q_j||² ≤C(1+beta^-1/(2^(j-1) epsilon)) by the form estimate on its upper enclosing subspace; this is true even though A does not reduce that subspace. Sum the norms (or use Cauchy–Schwarz on the orthogonal spectral bands) to obtain
```
 ||B_d|| = ||A^(1/2) w(H) A^(1/2)|| ≤ C M_1,
 M_1=1+log(2+d)+sqrt(d)/beta .                                    (1)
```
There is no cross-term sum over site dimension and no replacement of w by a massless resolvent. On the canonical d~beta³ log beta schedule, M_1=O(sqrt(beta log beta)).

## 2. Keep both form factors in the true Hessian

For any real entire deterministic mass profile h, J=H'_v=gamma5 diag h is selfadjoint, J²=diag h², and H''=0. The divided difference bound (root_score129 Eq. (2)) and true polynomial trace formula give
```
 |partial_h² F_d(v)|≤C sum_ij w_i w_j |J_ij|²
  = C Tr(w(H) J w(H) J).
```
Write w(H)=A^-1/2 B_d A^-1/2 and S=A^-1/2 J A^-1/2=S*. Cyclicity (no commutation of J with H or W) yields
```
 Tr(w J w J)=Tr[(B_d S)^2] ≤ ||B_d S||_HS²
  ≤ C M_1² ||S||_HS² ≤ C M_1² Tr(A^-2 J²).
```
Trace of the first expression is nonnegative since it is ||w^1/2 J w^1/2||_HS². The absolute inequality |Tr T²|≤||T||_HS² holds for any complex matrix T, by Cauchy on its ordered entries; the final inequality is weighted AM–GM in the eigenbasis of A as in lift_score129 §2. The same finite Wilson heat kernel domination of A^-2 gives its diagonal per-site trace ≤C(1+log beta) uniformly in the field (the periodic zero mode costs beta²/N⁴, small on this cofinal calendar). Thus the stronger full all-field bound is
```
 |partial_h² F_d(v)|≤ C M_1²(1+log beta)||h||₂²
      = O(beta (log beta)²) ||h||₂².                              (2)
```
The independent sparse-direction bound C M_1²||h||₁² and the older all-profile C(sqrt(d)+d/beta)||h||₂² of root_score129 remain true in parallel. There is no arbitrary-profile pointwise bounded spin occupation assumption; all matrices are the original one-particle ones, not physical transfer eigenvectors. Transfer (2) uniformly to F_r with the same Markov polynomial argument of root_score129 §3, absorbing the full trace superpolynomial remainder. The exact actual compressed q_r,x sup remains O(M_1) from that proof, including at singular raw D; this Hessian sharpening alone does not shrink it to O(1) on bad fields.

## 3. Actual MGF, constrained dual, no rare-event floor

With the same real amplitude ||h||∞≤kappa/beta and original per-mass pressure m, R87 §4 and (2) give
```
 log E_r exp[sum_x h_x(q_r,x-E_r q_r,x)]
 ≤ C(1+A_m)||h||₂²
   + C M_1² min{(1+log beta)||h||₂²,||h||₁²} + eps_sp .           (3)
```
The same direct signed normalization, pointwise nonzero-profile clipped lift upper bound, and actual two chessboards are retained; no comparison by TV of exponential moments. On the improved R96 refined common selected mass A_m=O(beta^1/3), the actual all-profile MGF coefficient is O(beta(log beta)²), rather than R87 O(beta³ log beta) or root_score129's intermediate O(beta² log beta). With uniform per-mass average the coefficient is O(beta^4/3) since E A_m≤C beta^4/3 (lift_score129 §3). If a single fixed profile h is common to all masses, the proof in lift_score129 §4 retains the unmarked homogeneous-pressure increments through the two chessboards, then Fubini gives average of separate log-MGFs bounded by C beta^1/3||h||₂² plus the Hessian cost in (3) and eps_sp. This is not an exponential moment of the mass mixture or an identical profile selected after mass-wise observations.

For the direct all-field entropy inequality let B_mgf=C(1+A_m+M_1²(1+log beta)) with a large fixed constant, Delta=E_nu q_r−E_r q_r under any positive comparison nu, Drel=D(nu||mu_r). The smaller B_mgf does **not** ensure Delta/(2B_mgf) lies in the allowed cube. Optimize the permitted coordinatewise clipped direction:
```
 h_x=sgn(Delta_x) min{|Delta_x|/(2 B_mgf), kappa/beta}.
```
The entropy variational inequality applied to this deterministic h and (3) proves
```
 sum_x min{Delta_x²/(4 B_mgf), (kappa/(2 beta)) |Delta_x|}
     ≤ Drel + eps_sp .                                            (4)
```
Indeed at the unsaturated optimum the dual cost is Delta²/(4B_mgf); beyond it h Delta−B_mgf h²≥kappa|Delta|/(2 beta) since |Delta|≥2B_mgf kappa/beta. Each is at least the stated minimum. This is an actual restricted-amplitude response, not a bound using an illegal optimizer. Using |Delta_x|≤C M_1 from the all-field q_r sup, or enlarging the quadratic coefficient so the unrestricted optimizer in this cube is legitimate, gives the full-vector inequality
```
 ||Delta||₂² ≤ C (B_mgf+beta M_1) [Drel+eps_sp].
```
Here the genuine all-profile entropy coefficient is O(beta^(3/2) sqrt(log beta)) at the improved selected mass and in per-mass coefficient average, because beta M_1 dominates beta log² beta and beta^4/3 cofinally. At any fixed mass keep its actual A_m. Consequently the original R87 mixed event-source price holds for every p=mu_r(A)>0,
```
 sum_x |Cov_r(q_x,1_A)|² ≤ C (B_mgf+beta M_1) p² [log(1/p)+eps_sp].
```
No rarity threshold and no extrapolation to extensive odd/noncompatible sources. When Delta is small the sharper unsaturated price in (4) is available. For the gapped held lift, use lift_score129's better Hessian O(log beta), sup q_l O(1), and entropy O(beta+1+A_m); the direct compact and lifted inequalities are different statements.

No result here improves the physical a-power, proves the missing soft wall redraw variance, or closes D06. Lean finite helpers and exact Python checks in RootScore129, LiftScore129 and FormScore129 verify only the finite scalar/operator arithmetic supporting this analytic proof.
