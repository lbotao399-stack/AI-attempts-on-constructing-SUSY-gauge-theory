# R129: one full spatial slice costs no borderline logarithm in the actual scalar mass curvature

D06 Issue #300 / evidence PR #303. Original Wilson–Majorana strict-subpole all-AP equal-even calendar, β=4 log N; human Renko6626, native OpenAI Dot Astra score-review lane **author** of this extension. No Codex. Input commit `6dae6c35524a11a609d60122d2fede178a893c6c`; frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Same-round inputs: `lift_score129.md` blob `ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671`, `form_score129.md` blob `7f630b3ed6b99ca34f00316c66350e5af64b871c`, and their original source pins R78 `69cec95f49d52927e6a12e564e7cd27e2de68d43`, R87 `ef917c7b875f30f4472b435d31505faea48424c1`. This packet sharpens the **fieldwise** sum of all second mass-profile derivatives, on the true held-tag positive lift (all gauge fields) and on the smooth compressed representative (including singular fields). It is not an independent review of those inputs or physical many-body gap. An independent reviewer of this extension is separate.

**Claim.** Let the real scalar source direction h be supported on any set of temporal slices T, with completely unrestricted spatial profile/support including all N³ sites of a slice. At all real background profiles v of amplitude ≤κ/β, put d(t,u) for shortest periodic time distance and
```
 K_T = max_{t in T} sum_{u in T} exp(−c d(t,u)/sqrt(β))/(1+d(t,u)).
```
For h=0 all costs vanish; otherwise T is nonempty. In the literal held-tag lift and the actual R78 polynomial F_r, respectively,
```
 |∂_h² log w_l(v,U)| ≤ C K_T ||h||₂²,
 |∂_h² F_r(v,U)|     ≤ C M_1² K_T ||h||₂²,       M_1=1+log(2+d_poly)+sqrt(d_poly)/β.
                                                                    (1)
```
On the canonical d_poly≈β³ log β calendar, M_1²=O(β log β). For a single full slice, the lift price is O(1) times the spatial squared norm and the compressed price O(β log β), with no additional log(β) or volume factor. The older sparse ℓ¹² bound can be used if cheaper.

**Proof.** Let A=W+1/β from the actual covariant Wilson shifts and J be multiplication by h_x I (lift) or h_x γ5 (compact). The two separate, noncommuting proofs in the cited form notes bound the absolute Hessian by C times `||A^-1/2 J A^-1/2||_HS²`, with additional factor M_1² in the unlifted polynomial case. No gap for the unlifted operator is used there. As a trace, this square is `Tr[A^-1 J A^-1 J]`. The compact and lifted curves here are precisely the real site-scalar mass family of R87; this is not a change of regulator. On every field, each fiber kernel A^-1(x,y) has operator norm ≤G_β(x−y), the **periodic scalar** Green kernel with symbol `[1/β+Σ_i(1−cos k_i)]^-1`. Indeed integrate the unitary path bound for the heat semigroup, preserving every AP wrap with its actual unit-modulus sign, before taking the scalar domination. Positivity of G_β follows from its scalar walk. Trace expansion, fixed fiber dimension and ||γ5||=1 imply
```
 ||A^-1/2 J A^-1/2||_HS² ≤12 Σ_{x,y} |h_x h_y| G_β(x−y)².        (2)
```
In particular no assertion is made that the full **actual** susceptibility entries are pointwise bounded by G_β²: the factorization is a quadratic-form bound, not an entrywise bound on separate-site cross derivatives.

Write R(t)=Σ_{z spatial}G_β(z,t)². The scalar periodic Fourier transform and spatial Parseval give exactly
```
 R(t)=N^-3 Σ_{p spatial} |g(a_p,t)|²,    a_p=1/β+Σ_{i=1}^3 (1−cos p_i),
 g(a,t)=N^-1 Σ_{k time} exp(ikt)/(a+1−cos k).
```
Let l=d(t,0), λ=arcosh(1+a)>0, q=exp(−λ). The one-dimensional infinite resolvent is q^|t|/sinh λ: substitution in the discrete nearest-neighbor recurrence gives a unit delta at 0. Periodize the absolutely convergent series to obtain
```
 g(a,t)=(q^l+q^(N−l))/[(1−q^N)sqrt(a(a+2))].
```
This includes l=0 and the even antipode N/2; both images are retained. On the present range 1/β≤a≤7, λ≥c√a and N/√β→∞. Thus the denominator 1−q^N is bounded below, and `|g(a,t)|²≤C exp(−c l√a)/a`. For integer maximal spatial frequency radius j≥1 in shortest representatives, a_p≥c(j/N)², √a_p≥c(1/√β+j/N), and the shell has ≤C j² modes. Their normalized sum is at most
```
 (C/N) exp(−c l/√β) Σ_{1≤j≤N/2} exp(−c l j/N)
 ≤ C exp(−c l/√β)/(1+l),
```
by counting for l=0 and summing or integrating a decreasing exponential for l≥1. The spatial zero mode adds at most C β exp(−c l/√β)/N³, bounded by the same right side since l≤N/2. Hence R(t)≤C exp(−c l/√β)/(1+l). On T times all spatial positions the nonnegative kernel in (2) has row sum at most Σ_{u∈T} R(t−u), and the same column sum; symmetry and 2|h_x h_y|≤h_x²+h_y² prove (1). The compression-to-F_r error superpolynomial times ||h||₂² is absorbed since K_T≥1.

A contiguous slab of b time slices has K_T≤C[1+log(2+min(b,√β))]. More generally, if distinct points of T have circular spacing at least g≥1, the jth length-g bin on either ray contains O(1) points, so K_T≤C[1+g^-1 log(2+√β/g)]. This remains O(1) with arbitrarily many retained slices if g≥c' log β. These are geometry bounds on the **entire** Hessian, valid for arbitrary signs and arbitrary spatial Fourier profiles. Insert (1) into the same R87 real Taylor/chessboard proof to replace only the fermion Taylor term of its constrained MGF; e.g. at the R96 refined selected mass the compact full-slice coefficient is O(β log β) instead of O(β log²β), as the pressure cost is O(β^1/3). For the lift the homogeneous pressure may dominate, despite the log-free deterministic slice curvature. For the physical contiguous four-run packet b≈1/W≫√β there is no uniform new W power. This does not imply a decaying cross-Hessian for arbitrary remote slices, a restored Spin(4) law, an ungated signed MGF or closure of the D06 soft/intermediate band.
