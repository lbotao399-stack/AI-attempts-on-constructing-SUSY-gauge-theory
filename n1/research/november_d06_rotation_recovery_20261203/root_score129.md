# R129: all-field local covariant spectral density improves the actual compressed source MGF and microscopic fermion score

D06 Issue #300 / evidence PR #303; original Wilson–Majorana only, human Renko6626, native OpenAI Dot root author, separate native Astra review. Input 6dae6c35524a11a609d60122d2fede178a893c6c, current main 30547abd7e244914dc7db866fa854e93794b83bb, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex, route change, new G entry, score or credit claim. The literal finite-spacing original strict common-subpole, equal-even all-AP calendar, beta=4 log N, source and normalization are unchanged. This result improves the deterministic all-field response bounds of the **same** R78 positive compact log from R87 (not the physical many-body spectrum). It pays a full inverse power of beta in the direct all-profile quadratic MGF coefficient, with a sharper sparse-source bound, and reduces the uniform microscopic compressed fermion log force. It does not prove cofinal soft wall mixing or D06.

**Inputs.** Original Wilson fermion stencil and spin sections: R128 ward_derivative128.md (original D=m+K+W and B_i=T_i−I; review ward_derivative_review128.md), native PR53 @548321c0d44bf166c895ad11d69bf25978425a54 critical_mass_subpole_signed_chessboard.md blob f2f17d338387bba7ef075c905fcffe116fae9151 (1)–(5). R78 compressed_gibbs_heatbath.md blob 69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2. R87 actual_scalar_source_entropy.md blob ef917c7b875f30f4472b435d31505faea48424c1 §§1–5, (3),(6),(7). We replace only the deterministic Hessian estimate in R87 §4; the original positive lift domination at real inhomogeneous site masses and homogeneous-pressure selection remain exactly those proof inputs. R88 actual_point_to_set_entropy.md §2 already did a rank cut; the present proof instead controls derivatives and arbitrary mass profiles without any locality-gap assumption, rank cut or spectral inverse on bad fields.

## 1. Actual all-field local low-singular-value weight

For a real site profile v with |v|_∞≤kappa/beta in the original admitted mass window, put
```
 D_v=K+W+M_v,  M_v=diag(m+v_x),  K*=-K,
 W=1/2 sum_i (T_i-I)*(T_i-I)≥0,
 H_v=gamma5 D_v=H_v*,  H_v²=D_v*D_v,
 A=W+beta^-1 I.
```
T_i is the actual unitary spin-color covariant translation with the AP transition sign where required. For any real compact field and such profile M_v≥−c_0/beta I. The constant c_0 does not depend on U or v. All norm margins B>sup||D_v|| have the fixed slack of R78/R87 §4. Let E_x insert the 12-component spin/color fiber and P_s=1_{[-s,s]}(H_v), including any zero eigenvalues, s≥0. For every psi in ran P_s,
```
 <psi,W psi> = Re <psi,D_v psi> - <psi,M_v psi>
              ≤ (s+c_0/beta)||psi||².
```
Indeed ||D_v psi||=||H_v psi||≤s||psi||. Therefore ||A^(1/2)P_s||²≤s+(c_0+1)/beta. No Loewner claim W≤|H_v| for arbitrary vectors is made.

Every fiber diagonal of A^-1 is bounded in operator norm by a constant, uniformly in the compact field including strongly curved, bad, or exactly singular fields. To see this, W=4I−(1/2) sum_i(T_i+T_i*). Expand the heat semigroup in the unitary hopping sum (spin AP signs have norm one). The norm of each fiber entry of e^{-tW} is bounded by the scalar periodic positive heat kernel of the same nearest-neighbor walk, including all finite-period paths and winding. Integrating e^{-t/beta} gives the diagonal scalar Fourier average
```
 N^-4 sum_{k in (2pi/N)Z_N^4} 1/[beta^-1+sum_i(1−cos k_i)].
```
The zero term beta/N^4 is bounded; for other modes take max-norm lattice representatives j with |j|_∞=l and use denominator≥c(l/N)², at most C l³ representatives at shell l. The sum costs C N^-2 sum_{l=1}^{N/2} l≤C. Hence ||A^-1/2 E_x||≤C even with every AP seam and no pointwise smoothness. This argument uses beta=O(log N) only for the zero term, not the native Pfaffian gap.

Factor P_s E_x=P_s A^(1/2) A^-1/2 E_x. This gives the all-field local weight
```
 rho_s(x) = Tr_f E_x* P_s E_x ≤ C(s+beta^-1).                         (1)
```
The trace dimension is fixed 12. We do not assert the stronger averaged density estimate fieldwise, a bound on sup of an individual eigenvector after removing all mass, or a physical spectral energy bound.

## 2. A regularized odd spectral derivative: all-field two powers

Use the **same** R78 monotone intermediate log polynomial L_d(t)=log B²−sum_{j=1}^d(1−t/B²)^j/j, d=ceil(beta³ log beta), F_d(v)=Tr L_d(H_v²)/4. Set epsilon=B/sqrt(d) and
```
 f_d(t)=t L'_d(t²) = [1−(1−t²/B²)^d]/t, f_d(0)=0,
 w_d(t)=1/(|t|+epsilon).
```
The apparent t=0 quotient is a polynomial, not a divided Pfaffian. On |t|≤B, |f_d(t)|≤min(d|t|/B²,1/|t|) gives |f_d(t)|≤2 w_d(t).
For t≠0,
```
 f'_d(t)=2d/B² (1−t²/B²)^(d−1)
          − [1−(1−t²/B²)^d]/t².
```
For d≥2, first term is bounded by C epsilon^-2 exp(-t²/(2epsilon²)), hence by C/(|t|+epsilon)²; second by min(epsilon^-2, |t|^-2), with the same enlarged constant. The endpoint t=0 has f'_d(0)=d/B². The finitely many d<2 are immaterial and covered by larger constants. On a same-sign interval, integration of this derivative gives exactly the product of inverse endpoint shifted absolute values, since for 0≤x<y,
```
 (y-x)^-1 int_x^y (t+epsilon)^-2 dt = ((x+epsilon)(y+epsilon))^-1 .
```
For x,y opposite signs and |x|+|y|≥epsilon, the sum of the two bounds on f divided by |x|+|y| is at most 6/[(|x|+epsilon)(|y|+epsilon)]. If |x|+|y|<epsilon, the uniform derivative bound epsilon^-2 controls the divided difference, with factor ≤4 in this product. Equal eigenvalues use the ordinary derivative. Thus all x,y in the spectral interval, including both zero, satisfy
```
 |f_d^[1](x,y)| ≤ C w_d(x) w_d(y).                                  (2)
```

From (1), split at [−epsilon,epsilon] then dyadic magnitude bands 2^j epsilon<|t|≤2^(j+1)epsilon up to B. Each band has local density ≤C(2^(j+1)epsilon+beta^-1). On the first interval w_d≤epsilon^-1; on the jth band w_d≤(2^j epsilon)^-1. Consequently the **actual weighted local traces** obey
```
 S_1 := sup_x Tr_f E_x* w_d(H_v) E_x
      ≤ C[1+log(2+d)+sqrt(d)/beta],
 S_2 := sup_x Tr_f E_x* w_d(H_v)^2 E_x
      ≤ C[sqrt(d)+d/beta] .                                          (3)
```
Constants include fixed B and c_0. Each term of the first dyadic sum costs O(1 + 2^-j/(beta epsilon)); the second costs O(2^-j/epsilon + 2^-2j/(beta epsilon²)), geometric with no log factor beyond d. This is deterministic for every U, profile v, even zero singulars. With d as above, S_1=O(sqrt(beta log beta)), S_2=O(beta² log beta). We keep these powers separate.

## 3. Derivatives of the genuine finite log; an all-profile Hessian and a sparse bound

On a real differentiable compatible path H_v(t) of selfadjoint matrices, at a fixed t use the actual eigenbasis for H_v. For polynomial trace F_d the exact two derivatives (cyclic trace and polynomial derivative of f_d) are
```
 F'_d=(1/2) Tr f_d(H_v) H'_v,
 F''_d=(1/2) [sum_ij f_d^[1](lambda_i,lambda_j)|H'_v,ij|²
                       + Tr f_d(H_v) H''_v].                        (4)
```
Repeated eigenvalues are allowed: the matrix derivative of a polynomial in an eigenbasis is the divided difference with the ordinary derivative on the diagonal, by expanding a monomial. No positivity of the signed second derivative is imposed. H'_v is selfadjoint. A finite-stencil variation supported on a fixed number of sites, with H'=P_S H' P_S and bounded norm, satisfies |Tr f_d(H) H'|≤C |S| S_1. Indeed write f_d(H)=w(H)^1/2 b(H) w(H)^1/2 with ||b||≤2; by trace duality the trace against H' is controlled by ||H'|| Tr w(H)^1/2 P_S w(H)^1/2. For a single additive mass at x this proves |q_{d,x}|≤C S_1. For a single fundamental link geodesic U_e(t)=exp(tX)U_e, generator normalized in SU(2), H',H'' have support only on endpoint sites and fixed norm bounds (adjoint representation derivative and the same AP hop). Hence the whole log force is O(S_1), and the second derivative at this link is O(S_1²+S_1) using (2),(4) and the finite-rank factorization
```
 sum_ij w_i w_j |H'ij|² = ||w(H)^1/2 H' w(H)^1/2||_HS²
                       ≤ C (Tr P_S w(H))² .
```
The Wilson gauge action's log force itself is O(beta); thus the actual ungated R78 real one-link log density is uniformly O(beta)-Lipschitz, rather than the previous estimate O(beta+r²(1+log d)) in R85/R88. This is not a uniform conditional gap or a curvature convexity estimate.

For **any deterministic entire real mass profile direction h**, H'=gamma5 diag h is a constant selfadjoint multiplication and H''=0. By (2),(4) and w_i w_j≤(w_i²+w_j²)/2,
```
 |partial_h² F_d(v)|
 ≤ C sum_ij w_i w_j |H'ij|²
 ≤ C Tr [w(H_v)^2 (H')²]
 = C sum_x h_x² Tr_f E_x* w(H_v)^2 E_x
 ≤ C S_2 ||h||_2².                                                 (5)
```
In particular this is uniform in the full extensive support and includes all cross terms. A separate sparse-direction estimate follows by expressing H' as sum_x h_x E_x gamma5 E_x* before taking the Hilbert–Schmidt norm. The triangle inequality yields ||w^1/2 H' w^1/2||_HS≤C S_1 sum_x|h_x|. Thus also
```
 |partial_h² F_d(v)|≤C S_1² ||h||_1².                              (6)
```
E.g. fixed roster k sites costs C k beta log beta ||h||_2² (take min with (5)); no assumption of a site-diagonal Hessian. No application to complex/noncompatible or Grassmann-odd source amplitudes without a new proof.

In each estimate above replace F_d by the **actual** F_r of R78. The uniform R78 trace sup error is O(V H_d exp(-r²/d)), superpolynomial on the log calendar, over all matrices with the fixed norm margin (not merely on good fields). For masses use the real line v+t h/||h||∞ with fixed small t interval staying inside that margin; the difference is a polynomial of degree≤2d. Markov at the center bounds first and second derivatives by the respective fixed d² and d⁴ price times the sup error, restoring ||h||∞ or ||h||∞². The second error is superpoly ||h||₂² and also superpoly ||h||₁² for the sparse bound. Zero h trivial. For a real unit SU(2) one-link path, adjoint shifts have fixed bounded trigonometric degree, so the difference is a trigonometric polynomial in t of degree≤C d. Bernstein (or elementary coefficient bound C d^3 for two derivatives) at all real t pays a fixed polynomial in d. Seam inversion transforms the two actual orientations but is still trigonometric. Thus the same (3)–(6) hold for F_r after absorbing superpoly, including |q_{r,x}|≤C S_1 on every field. No ratio of derivatives of a singular Pfaffian is used.

## 4. Improved actual direct scalar exponential moment, and a distinct sparse version

Keep the R87 refined selected common mass or per-mass average, homogeneous pressure slope q_A(m), maximal price A_m, uniform real site perturbation |h|∞≤kappa/beta. R87 §4 used exact all-field clipping and the fixed native lift at its base mass:
```
 exp[-beta E+F_r(h)] ≤ exp(eps_sp) w_l(h,U),
 Z_l(h)/Z_A(m) ≤ exp[q_A(m) sum h_x + C(1+A_m)||h||₂² + eps_sp],
 Z_r(0)/Z_A(m)=1+sp,  |E_r q_{r,x}−q_A(m)|=sp.
```
These are the original homogeneous signed normalization and positive lift perturbation; not an inhomogeneous signed partition lower bound. R87 proved these independent of the size of the subsequent deterministic Hessian estimate. All finite polynomial factors in N and beta are absorbed. Use Taylor's integral formula along the real profile v=t h, t in [0,1], choosing (5) or (6) there. Every such v stays inside the same admitted amplitude and fixed norm margin, and (1) needs only the uniform lower bound on its actual real diagonal mass. The actual direct positive-law MGF becomes
```
 log E_r exp[ sum_x h_x(q_{r,x}−E_r q_{r,x}) ]
 ≤ C(1+A_m)||h||₂² + C min{S_2 ||h||₂², S_1² ||h||₁²} + eps_sp .     (7)
```
This improves R87 §4 O(d) to S_2=O(beta² log beta), one full beta power, on the canonical d~beta³ logbeta calendar. The uniform selected or averaged quadratic coefficient is Bnew=C(beta² log beta+1+A_m); average A_m=O(beta²) by R87. No transfer by TV of an unbounded extensive exponential observable and no independence assumption. The positive native lift's older O(beta²) coefficient is still sharper when it applies, but this is the **literal compact law** coefficient for arbitrarily rare events without a TV floor and an improved sparse variant.

For `Delta=E_nu q_r−E_r q_r`, every real absolutely continuous law nu with finite entropy has sup |Delta_x|≤2 C S_1. The choice h=Delta/(2Bnew) lies within kappa/beta for sufficiently large beta (the ratio is O(beta^-3/2 (log beta)^-1/2), smaller than beta^-1). Therefore the variational inequality and (7) prove
```
 ||Delta||₂² ≤ 4 Bnew [D(nu||mu_r)+eps_sp];
 sum_x |Cov_r(q_x,1_A)|² ≤ 4 Bnew p²[log(1/p)+eps_sp],
    p=mu_r(A)>0 .                                                  (8)
```
The second inequality uses nu=mu_r(.|A) and holds at every p, no finite rare probability threshold. For a sparse deterministic |h|∞≤kappa/beta retain the better second term in (7), **not** an unrestricted entropy-vector estimate with B replaced by k S1² (the unconstrained optimizer may leave the allowed amplitude). All averages remain per-mass centered; neither (7) nor (8) asserts covariance of a mass mixture.

## 5. What this does and does not resolve

Actual one-link score now O(beta) for the full ungated R78 real action; small geodesic changes of fixed padded-tree near-identity off-tree links (O(sqrt(log beta/beta)) in the R128 fixed weak brick) cost O(log beta) for the full fermion log, not a sum over its growing complete site-factor read. The separate R129 soft lane derives a stronger rank/boundary version for growing boxes. No identification of those local switches with the full outer-wall re-pair or uniform source-Walsh energy. The new direct MGF alone cannot pay the genuine middle relaxation bracket or the physical H3 power, even with the sparse-direction bound. The remaining task is actual source-specific attenuation or signed angular cancellation on the same measure, not generic replacement by positive cut fields or a claim on the overlap route.

Verification: RootScore129.lean and verify_root_score129.py support finite product/weight inequalities, exact polynomial divided differences including zero and same/opposite sign, the weighted HS trace estimate and actual finite Wilson stencil test; not a continuum proof or a proof of previously cited analytic sources in Lean. Independent separately attributed review accompanies this result.
