# R129 addendum: sharper original positive-lift scalar MGF from the uniform covariant form inverse

D06 Issue #300 / evidence PR #303, input 6dae6c35524a11a609d60122d2fede178a893c6c, original Wilson–Majorana only, unchanged frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Human Renko6626, native Dot root, independent AI review. Same strict interior common-subpole calendar and original positive native *held-tag lift* used by R87, no Codex. The all-field compressed-law result is separate (root_score129.md, direct coefficient beta² log beta). This addendum improves R87's original native tagged positive-lift MGF to the borderline log-beta Hessian and the selected entropy coefficient itself, with no all-fields inverse for the original unlifted D. No physical D06 closure.

**Pinned actual inputs:** R87 actual_scalar_source_entropy.md blob ef917c7b875f30f4472b435d31505faea48424c1 §§1–3 and (3),(4),(7),(9),(10); native PR53 548321c0d44bf166c895ad11d69bf25978425a54 critical_mass_subpole_signed_chessboard.md f2f17d338387bba7ef075c905fcffe116fae9151 (1)–(5); source mass maximal estimate as specified in R87 §1, strengthened by R96 actual_sobolev_band.md blob 5080c733f72bee26304f6e6da128f2bc74f3f0b2 and actual_sobolev_r96_review.md blob 2bd23678a515f096c9ea632c9e8154470646583c §4, with R92 actual_rooted_green_comparison.md 55194eedbca562472f73a3b4018121023c26d23e and mass_selected_variance.md 6e375e82bda22bd6461ccc709a09c4aae4006424. The pointwise lift here is the actual diagonal correction of R87: A_tag=c_1 P_mark/beta, H_tag=(I+lambda A_tag)^(-1) A_tag ≥0 (lambda native positive), held fixed as the real diagonal mass profile varies. This notation A_tag is distinct from the covariant form A below. In R87 §2, D_{l,v}=D_m+H_tag+diag(v) is gapped with ||D_{l,v}^-1||≤C beta and has the same positive Pfaffian orientation for every real compact field, all |v|∞≤kappa/beta (small fixed kappa by the original Neumann margin). No derivative of the mark or clipping, which is held fixed. All spin seams are inherited.

## 1. Uniform covariant form inverse of the literal held lift

Write D=D_{l,v}=W+K+M_v+H_tag with W,K as in root_score129 §1, M_v=diag(m+v)≥−c_0/beta I, and H_tag nonnegative scalar multiplication. Set A=W+beta^-1 I, delta=(c_0+1)/beta (enlarge c_0 if needed), D_+=D+delta I. Its real part is at least A. Since A is strictly positive, B=A^-1/2 D_+ A^-1/2 has real part at least I, so ||B u||≥||u|| by Cauchy–Schwarz, and finite-dimensional invertibility gives
```
 ||A^1/2 D_+^-1 A^1/2||≤1.
```
This is a true nonnormal accretive inverse statement, not a spectral gap estimate of the physical transfer. Denote G=D^-1 (exists everywhere for this specific lift) and G_+=D_+^-1. The exact twice-iterated resolvent identity, with the actual same shifted matrix, is
```
 G=G_+ + delta G_+² + delta² G_+ G G_+ .
```
Use ||G||≤C beta from the genuine original PR53/R87 lift. Because A≥beta^-1 I, each one-sided G_+ norm with A^1/2 on its other side is ≤sqrt(beta). Hence the three sandwiched terms are bounded by 1, delta beta and C delta² beta². In particular
```
 ||A^1/2 G A^1/2|| ≤ C.                                             (1)
```
There is no appeal to products of independently chosen gauge histories. This same form argument is used for the genuine unlifted *good* Ward inverse in the separately authored R129 Ward lane; here the all-field gap comes from the original actual native held lift, rather than deleting bad fields. The scalar real mass profile preserves the mass and accretive assumptions everywhere.

By the periodic scalar heat kernel upper bound in root_score129 §1 (finite torus AP signs of norm one), ||A^-1/2 E_x||≤C uniformly. Also ||A^-1/2||≤sqrt(beta). Equation (1) gives
```
 ||E_x* G E_y|| ≤ C,       ||G E_y||_HS² + ||E_y* G||_HS² ≤ C beta       (2)
```
for all x,y, with fixed spin-color dimensions. This includes every marked and unmarked field, not just a positive-probability smooth set. The original positive-lift one-site raw scalar mark is q_l,x=1/2 Tr_f E_x* G E_x at v=0, real by gamma5 Hermiticity; thus |q_l,x|≤C instead of C beta. No claim of small interacting connected covariance follows simply from boundedness.

## 2. Improved arbitrary-profile and sparse Hessian of the exact positive Pfaffian

Let w_l(v,U) be the actual positive held lift weight of R87 §2, with unchanged gauge and determinant prefactor. For real diagonal direction h along v=t h, differentiation of the genuine nonsingular Pfaffian gives the first derivative sum_x h_x q_l,x(v), and second derivative
```
 d_h² log w_l(v,U) = -(1/2) Tr(G diag h G diag h).
```
This is the exact original trace for one Majorana. For the absolute trace, expand over sites and bound by
```
 (1/2) sum_xy |h_x h_y| ||G_xy||_HS ||G_yx||_HS .
```
The symmetric nonnegative kernel K_xy=||G_xy||_HS ||G_yx||_HS has each row sum ≤C beta by (2) and row/column Cauchy–Schwarz. Either use 2|h_x h_y|≤h_x²+h_y² and symmetry, or apply the scalar Schur bound, giving
```
 |d_h² log w_l(v,U)|≤ C beta ||h||_2² .
```
The same kernel has uniform entries ≤C by (2), giving the distinct sparse bound C||h||_1². But the **full form product** is stronger in dimension four, as the independent reviewer observed. Put B=A^1/2 G A^1/2 (bounded by (1)), J=diag h and S=A^-1/2 J A^-1/2=S*. By cyclicity,
```
 |Tr(G J G J)|=|Tr[(B S)^2]|≤||B S||_HS²≤C ||S||_HS²
 = C Tr(A^-1 J A^-1 J) ≤ C Tr(A^-2 J²).
```
The last inequality is the weighted scalar AM–GM in the eigenbasis of A, summing (a_i^-1 a_j^-1)|J_ij|²; symmetry J*=J makes the two squared terms identical after reindexing. No commutation of G, W or J. The heat kernel argument for A^-1 extends to A^-2 by integrating t e^(-t/beta)e^(-tW). Its scalar periodic diagonal Fourier bound is
```
 N^-4 sum_k [beta^-1+sum_i(1−cos k_i)]^-2 ≤ C [1+log beta+beta²/N⁴].
```
The zero mode costs beta²/N⁴. At shells l≤N/sqrt(beta), the denominator is ≥beta^-1 and at most C(N/sqrt(beta))^4 nonzero modes contribute O(1). At l>N/sqrt(beta), use denominator≥c(l/N)^2 and C l³ shell count to get sum C/l≤C(1+log beta). On the cofinal log calendar the zero cost is bounded. Thus for all fields and permitted real profiles the stronger bound is
```
 |d_h² log w_l(v,U)|≤ C min{(1+log beta)||h||_2², ||h||_1²}.         (3)
```
This is the actual borderline four-dimensional deterministic Hessian, not an average over almost-flat fields. The simpler O(beta) row-mass bound remains valid for uses with the two separate blocks. The constants are volume independent and no Green blocks are independent.

## 3. Direct actual MGF, entropy, and standing limitations

Taylor's real integral formula and the unchanged actual positive chessboard estimate R87 §2 (3) now yield
```
 log E_l exp[sum_x h_x(q_l,x-E_l q_l,x)]
 ≤ C(1+A_m)||h||_2² + C min{(1+log beta)||h||_2²,||h||_1²}+eps_N,          (4)
```
with the very same amplitude ||h||∞≤kappa/beta and eps_N=O(exp(-c beta²)). R87's first-mark comparison to q_A and actual original normalization still holds (lower derivative comparison not changed), and every profile appears before integrating, not after a TV comparison of an extensive exponential. On the refined common selected masses of R87 §1, A_m=O(beta^15/16), so the selected direct MGF quadratic coefficient C(1+log beta+A_m)=O(beta^15/16) already improves R87 O(beta²). The mass-average coefficient can be sharpened using R96, as independently noticed by the reviewer: on any fixed enlarged strict interval I' of length Theta(1/beta), R96 actual_sobolev_r96_review §4 derives int_{I'} g≤C(beta^-2/3+beta^-1) with g≥0. The R87 weak (1,1) maximal argument then gives Pr_I(A_m>u)≤C beta^(1/3)/u, with A_m≤C V beta² as before. Integrating this bound costs just log(V beta²)=O(beta), so E_I A_m=O(beta^(4/3)) and the improved common positive-fraction selection gives A_m=O(beta^(1/3)). Thus the direct MGF has E_I B_l,mgf=O(beta^(4/3)) instead of O(beta²), and the refined selected B_l,mgf=O(beta^(1/3)). This distinction is needed because assuming selected A_m at every mass would be invalid. For simultaneous selection of multiple suppliers use the true common positive-fraction intersection (choose each threshold to fail on less than the corresponding fraction); no arbitrary prescribed or tuned mass gains this price.

The direct entropy dual requires the amplitude constraint: since q_l sup≤C, Delta=(E_nu q_l−E_l q_l) has sup≤2C, use the enlarged B_l,new=C(beta+1+A_m)≥C' beta with C' large enough rather than the smaller pure MGF coefficient. Thus h=Delta/(2 B_l,new) remains admissible, and
```
 ||Delta||_2²≤4 B_l,new [D(nu||mu_l)+eps_N].                        (5)
```
The unrestricted sparse coefficient by itself need not make the optimizing profile admissible; retain the constrained statement (4) for that version. R87 §6 already proved transfer of **bounded conditional projection variances**, not exponential moments: with the same fixed observation kernel and the same R78 original-compressed comparison, its argument (9)–(10) uses only this entropy coefficient, so directly obtains sum_x Var_l(E[q_l,x|J])≤4B_l,new(C s t^4+eps_N), and its genuine compressed counterpart with the prior sp discrepancy. The R88 point-to-set proof via finite discretization of the compressed source roster likewise replaces B_m by this improved B_l,new if and only if the same entropy estimate and admissible same-mass conditions are used. For example the selected-mass point-to-set bound at l≫R becomes C beta log beta/l plus sp; the mass-averaged point-to-set bound becomes C beta^(4/3) log beta/l plus sp. Combining with the actual R96 M_m selected/average O(beta^(1/3)), the R88 far squared-tail of the selected kernel is O(beta^(4/3) log beta/l); for the *averaged per-mass centered kernel* it is O(beta^(5/3) log beta/l) by the direct-integral argument (not a claim about E_m ||C_m||² or a product of unrelated same-mass averages). These remain polylog improvements, not the physical l^-6 or anisotropic cancellation sought by D06.

## 4. Fixed-profile mass-average log-MGF without the maximal-log loss (independent review suggestion)

There is a further distinct gain when one deterministic real profile h is held the same over the full mass interval I. Return to R87 §2 *before* the maximal estimate (1): after the two actual chessboards the unmarked contribution of each block is bounded above by the exponential of sum_{x in B}[p(m+h_x)−p(m)], with p=log Z_A/V. The lower bound on this chosen upper block price needed for the marked sum follows from |q_A|≤C on the enlarged interval I', since every |h_x|≤kappa/beta. Hence the marked-root absolute numerator bound and resulting exp(−c beta²) intercept are unchanged. The uniform normalized lift and center comparison and our new deterministic Hessian then give, for each individual mass,
```
 log E_{l,m} exp[sum h_x(q_l,x−E_{l,m}q_l,x)]
 ≤ sum_x[p(m+h_x)−p(m)−h_x p'(m)]
     + C min{(1+log beta)||h||₂²,||h||₁²} + eps_N .
```
For fixed t∈[−kappa/beta,kappa/beta] the exact integral Taylor identity and R96 enlarged-strip g control yield
```
 E_{m in I} |p(m+t)−p(m)−t p'(m)|
 ≤ t² int_0^1 (1−u) E_{m in I}|p''(m+u t)| du
 ≤ C (1+beta^(1/3)) t² .
```
The last step uses p''=g−q_A/(1+m), and for each fixed u,t the interval I+u t lies in I', with its integral of g at most int_{I'} g; |I|=Theta(1/beta). Consequently
```
 E_m log E_{l,m} exp[sum h_x(q_l,x−E_{l,m}q_l,x)]
 ≤ C(1+beta^(1/3)) ||h||₂²
       + C min{(1+log beta) ||h||₂²,||h||₁²} + eps_N .                   (6)
```
Here the order is an *average of logarithms of the separate centered MGFs*. Neither log of the average of their exponentials nor a profile h_m chosen after mass-dependent observations is asserted. With any family of individual mass-wise positive comparison laws nu_m, average the entropy variational inequality using **the same** deterministic h. The bounded sup q_l≤C ensures h=(E_m Delta_m)/(2 C_0 beta) is admissible for C_0 large. It follows
```
 ||E_m Delta_m||₂²≤C beta [E_m D(nu_m||mu_{l,m})+eps_N] .        (7)
```
This may be useful for a common-mass-profile response, but does not bound E_m||Delta_m||₂² at the O(beta) price nor an uncontrolled mass-mixture conditional law. No transfer by TV of an extensive exponential. For adaptive mass-wise h_m retain (4)–(5).

RootScore129.lean and verify_root_score129.py support the shared finite local spectral arguments; LiftScore129.lean and verify_lift_score129.py replay the additional exact noncommuting inverse identity and profile-weight estimates with actual source pins. Independently reviewed analytic form and thermal/positive-lift hypotheses remain essential. No all-field massless inverse of *unlifted* D, full signed MGF at arbitrary profiles, common D10 limit, physical rotation bound, score change, or credit claim.
