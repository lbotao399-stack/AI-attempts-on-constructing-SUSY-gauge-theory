# A physically payable nonlinear Haar score for a growing band of the actual interacting second Born insertion

D06 Issue #300 / PR #303, Wilson–Majorana only, operator Renko6626. Native Dot Astra R96 far-Born lane (AI derivation, not external review), no Codex. Input PR #303 at `1f02ecbbed2306fee0cb969367dcc5fd732badad`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Numbers below are uniform in the **strict** negative mass strip of the input, not a critical-mass or D06 claim. No assumption on any R96 Sobolev rate.

**Result.** On the R78 positive representative of the actual theory there is an explicit, bounded, gauge-invariant scalar Haar divergence `s_x` such that, for a growing polynomial filter of the *interacting middle resolvent*, the centered first plus filtered second Born mark is approximated strongly as
```
 || β [B_x + Q_{J,x} − E(B_x+Q_{J,x}) − s_x] ||_t
         ≤ C_t β^(−3/32) log(2+β),    1≤t<2,
         ≤ C_ε β^(−3/32+ε)            in L².                         (1)
```
Here J=floor(β^(1/80)), B is the R95 entire traced first Born, and Q_J is defined in (3) below on every field, not a free inverse evaluated on an independent law. Both score cross terms and the score self term in the regulated physical two-mass angular covariance, **exactly added back** after subtracting s from the true mass mark, jointly cost O_F(a² poly(β))+superpoly. This does *not* physically pay the whole B+Q_J: the residual in (1) is only inverse-logarithmically small, without an all-distance summability estimate. Nor is a nonzero fraction of physical spectral mass captured. Beyond this filtered contribution the interacting low-middle resolvent remains. A shrunk-window projector for the microscopic Wilson–Dirac operator is not an OS transfer gap.

## 1. Actual inputs and exact filter

Use positive finite-range μ=μ_r, on the full original links, log density −βE+F_r, closed-word source q=q_{r,x} complete radius ρ=O(r), r=O(β² log(2+β)), β=4log N/K, all AP seams, m∈[−b₂/β,−b₁/β], 0<b₁<b₂<b_pole. Original signed gauge readings of bounded functions restore at fixed polynomial prices by R78; the positive conditional/score statements are only on μ. Native protected event Γ and polynomial comparisons as in R78 blob `69cec95f49d52927e6a12e564e7cd27e2de68d43`; PR #53 @`548321c0d44bf166c895ad11d69bf25978425a54`, strict subpole signed chessboard Eqs (1)–(5), blob `f2f17d338387bba7ef075c905fcffe116fae9151`. The other literal inputs are R93 rooted Born identity `97e38095f5fa689a67004e551421ca3c2316e42f` (4), R94 fundamental/adjoint strip moments `cf11ba11c3c2b4897555913fa5e36de0b4096aee`, and R95
`actual_quantitative_maxwell.md` (`501831e0ab5fa1987532bb0e93731e3199a712a7`, (4)–(8)),
`actual_q_candidate.md` (`d2d8f7ce29ac3bdb404f8f8afe682192ce0c7d5e`, (1)–(4)), `actual_born_exponential_tail.md` (`9eb73b17c0c6282bc3466cdb49b3025ec99bcc35`, (1)–(3)).
At each x use the original coordinate-ordered tree rooted there, H'=γ₅D' the Hermitian Wilson–Majorana matrix in this frame, H₀ its free counterpart with identical seam and mass, Y=(H'−H₀)H₀⁻¹E_x. Fibers are fixed spin times adjoint color; traces below include all twelve columns. On Γ only,
```
 q_x = s₀(m)+ B_x + (1/2) Re Tr[Y* H'⁻¹ Y γ₅] + sp.                (2)
```
The good-event sp is the bounded polynomial representative error; never use the inverse on the bad complement. B has the R95 sign and free propagators on its two sides. Fix C above the uniform norms of H',H₀ by a fixed margin and set
```
 f_J(H)= (H/C²) Σ_{0≤j<J}(I−H²/C²)^j,
 Q_{J,x}=(1/2) Re Tr[Y* f_J(H') Y γ₅].                              (3)
```
The exact remaining middle factor on Γ is (I−H'²/C²)^J H'⁻¹. H' and its spectral polynomial commute, but not with Y or γ₅; no commuting of the latter is used. For |λ|≤C, |f_J(λ)|≤min(J|λ|/C²,1/|λ|)≤√J/C, with the continuous value at 0. Propagation of f_J is <2J in graph distance. This is a *smoothly filtered* spectral contribution, not a sharp band. On Γ the relative leftover factor at |λ|≥C sqrt(A logβ/J) is ≤β^(−A) for fixed A, eventually for every fixed A. This is not a polynomial in a.

## 2. Strong local quadratic proxy for (3) with its true interaction

Let L=floor(β^(1/4)), R=floor(β^(1/5)); take β sufficiently large for 4J<R≪L. Let V_z=√β Y_z (matrix into the site spin-color fiber). At each oriented neighboring pair z,w, its summands are b_zw⊗[√β(Ad U'_{zw}−I)] times the free column g_w (color identity); the signed hopping b includes γ₅ and the actual AP sign. Inverse oriented links are used on backward hops. The free bound |g_w|≤C(1+d(x,w))⁻³ and the R94 rooted adjoint chord give
```
 || |V_z|_HS ||_p ≤ C_p (1+d(x,z))^(−2−1/p),   p≥2 fixed.
 || ||1_{d>D} V||_HS ||_p ≤ C_p (1+D)^(−1/p).                      (4)
```
For the latter square before summing: L^(p/2) triangle and the four-dimensional dyadic shell count cost D^(−2/p) for the square. The complete V has all fixed HS moments bounded. R94's bound includes cut links at d≈N by the deterministic chord bound. There is no independence in (4).

Write V_i=1_{d≤R}V. The f_J(H') quadratic form with both inputs V_i differs from βQ_J by O_t(√J R^(−1/t)). Indeed every term with one input outside the ball can meet only the shell/exterior d>R−2J on the other side, by exact propagation. Use (4) with 2t on *both* high-radius inputs, Cauchy–Schwarz in the Hilbert fibers and Hölder on μ; the trace against γ₅ has operator factor one. No independence or scalar lattice pointwise estimate on the polynomial kernel is needed.

Replace the middle f_J(H') in the interior quadratic form by f_J(H₀), still with *the same V_i*. For each fixed p and any fixed ε₀>0,
```
 || max_{e in B(x,R+2J+3)} ||U'_e−I|| ||_p
       ≤ C_{p,ε₀} β^(−1/2) R^(1+ε₀).                                (5)
```
Use the rough fundamental bound C_b R/√β in each finite L^b (R95 fan proof), union over O(R⁴) edges with b≥p,4/ε₀; there is no all-link weak event. For H',H₀ all factors D_H=I−H²/C² have norm ≤1. In D_H'^j−D_H0^j the telescoping sum has j terms; D_H'−D_H0=−[H'(H'−H₀)+(H'−H₀)H₀]/C². Per term apply operators from the right to a vector supported at d≤R; the subvector at the sole difference sits in B(x,R+2J+2). The difference on such vectors has norm ≤C times the maximum (5) by the finite-degree block row/column Schur estimate; retain the universal operator bounds on other factors. The initial H'−H₀ term in f_J is handled likewise. This proves the restricted operator bound CJ² times the same local maximum, without placing a local restriction on the spectrum or perturbing the determinant. Multiplication by two bounded-moment V_i and Hölder gives cost C_t J² β^(−1/2)R^(1+ε₀).

For each oriented local edge e take the actual R95 fan S_e with oriented tree-loop boundary, |S_e|₁≤C(1+d_e). Choose S_{−e}=−S_e and common rooted chart for all components. Write A_e=√β u(U'_e), T(a)=−iσ·a/2, and Z_z for the linearized version of V_z obtained by replacing √β(Ad U'_e−I) on each hop by the real adjoint generator ad(T(F(S_e))). In this notation Lie algebra vectors and the generator matrix on the adjoint fiber are identified using the native T. Inverse SU(2) has u(U⁻¹)=−u(U), so the same linearization with negative sign is correct for the reverse edge. For all U∈SU(2),
```
 ||Ad U−I−ad(T(u(U)))|| ≤ C ||U−I||² .
```
This follows by expanding UXU*−X: the skew part of U−I is T(u), the scalar real part is O(||U−I||²), and the cross product is quadratic. It is a global remainder bound on the compact group, not an assumption that the fundamental lift follows from adjoint smallness. R95's fundamental rough chord and fan error ||A_e−F(S_e)||_b≤C_b(1+d_e)³/√β thus bound the generator substitution by C_b(1+d_e)³/√β in any fixed L^b. The free column factors (1+d_e)⁻³ cancel that growth. Consequently for Z_i restricted to d≤R,
```
 || ||V_i−Z_i||_HS ||_p ≤ C_p R²/√β, p≥2.
```
This costs the square root of the number of sites, not R⁴. Z_i has all fixed HS moments bounded because R²/√β≤1. In the free middle quadratic form replacement of the two exterior V_i by Z_i costs at most C_t√J R²/√β.

Let
```
 D(F)=(1/2) Re Tr[Z_i* f_J(H₀) Z_i γ₅]= Σ_{u,v} c_uv F_u F_v .     (6)
```
The sum is over deterministic rooted positive face/color coordinates; take real coefficients, e.g. symmetrize c_uv after taking the real part. No positivity of c_uv is required. For row z, the sum of HS norms of its deterministic face coefficient matrices in Z_i is ≤C(1+d_z)⁻² times its interior indicator; call this w_z. Its counting ℓ² norm squared is ≤C log(2+R). The nonnegative matrix |f_J(H₀)_{z,w}| (fixed fiber block norm) has row and column sums ≤C J² √J: at most C J⁴ entries by propagation, the row square-sum of the HS block norms is ≤12||f_J(H₀)||² (same for columns). Schur and the trace bound give Σ|c_uv|≤C J^(5/2)log(2+R). Importantly this absolute coefficient cost is taken **only after** the local middle operator replacement and (4); absolute values of rough global hopping paths do not enter.

## 3. Actual Haar divergence, strong error and its physically paid angular covariance

For each deterministic unit face/color u of (6), take R95's cutoff Green vector h_u, centered at that face in the common rooted x chart, ||h_u||₁≤CL. Its compact derivative support and base paths are all in B(x,C L). Let V_{h_u} denote the actual adapted Haar vector field there (it is not the mismatch matrix V above), and define
```
 Z_uv = −4 β^(−1/2) div_μ(F_v V_{h_u}),
 div_μ W = div_Haar W − β W E + W F_r.                                (7)
```
In the last formula W is the differentiating vector field. This is a smooth bounded gauge-coordinate reading; E Z_uv=0 exactly by Haar divergence on the compact product. For every 1≤t<2,
```
 ||F_u F_v − 4 P_{vu} − Z_uv||_t ≤ C_t β^(−1/8) .                     (8)
```
Here P is the R95 infinite curl projection including color delta and staggered face shifts. This is a strong random-variable inequality, not a claim of TV comparison. To see it, R95 (4)–(6) gives ||F_u−F(d₁ h_u)||_s ≤ C_s[L⁻¹ᐟ²+L³ᐟ²/√β], 1≤s<2. R95 (7) gives ||√β V_{h_u}E−F(d₁h_u)/4||_s and ||β⁻¹ᐟ² V_{h_u}F_v−(d₁h_u)_v||_s ≤ C_s L√((1+L)/β). Also |(d₁h_u)_v−P_vu|≤C L⁻⁴ and ||div_Haar V_{h_u}||∞+||V_{h_u}F_r||₂≤CL. In (7) the leading product is +4√β F_v V_{h_u}E, the derivative term is −4β⁻¹ᐟ² V_{h_u} F_v. Choose t<s<2 and use Hölder with the available all finite moments of F_v. The remaining Haar-divergence and fermion-drift terms divided by √β obey the same price. This proves (8), including its sign, without differentiating any remote spectator. In particular the strong statement requires no uniform bound for the conditional law at any individual exterior.

Write `s^Q_x=β⁻¹ Σ c_uv Z_uv`. By (4)–(8) and removal of the deterministic constant (centering costs at most 2),
```
 ||β (Q_J−E Q_J−s^Q_x)||_t ≤ C_t [
   √J R^(−1/t) + J²R^(1+ε₀)/√β + √J R²/√β
                          + J^(5/2) log(2+R) β^(−1/8) ].               (9)
```
The R95 actual B insertion has fitting *in the same root*: use its deterministic quadratic fan coefficient c^B_uv from R95 (1)–(3), with this R. Its ℓ¹ norm is ≤C log(2+R), and its L^t random-variable error before the score replacement is O_t(R^(−1/t)+R²/√β). Hence `s^B=β⁻¹ Σ c^B_uv Z_uv` satisfies the same (smaller) right side. Set s=s^B+s^Q. For t<2, R^(−1/t)≤O(β^(−1/10)); ε₀=1/4 suffices in the Duhamel term. Since 1/160−1/10=−3/32, 1/160+2/5−1/2=−3/32 and (5/2)/80−1/8=−3/32, (9) proves (1). Supremum of the entire error grows at most β^c for fixed c: ||Y||_HS≤C deterministically (bounded hopping difference times free-column HS bound), |B|≤C, ||f_J||≤C√J, |F_v|≤C√β, and V_{h_u}F_v, divergence, action derivative and V_{h_u}F_r have polynomial-β deterministic sup. For the last term use R85's deterministic single-link score ≤C[β+r²(1+log d)], times ||h_u||₁; the differentiated F_v and adapted coefficients use simple rooted paths of only O(L) links and bounded generator coefficients. The coefficient sums above are polynomial. Interpolating L^t against that sup with t fixed sufficiently close to 2, absorbing log, gives (1)'s L² version, with ε only. No uniform endpoint estimate at ε=0.

The derivative support of V_{h_u} is the moved links in the compact Green box of radius CL, regardless of the explicit dependence of its coefficients upon tree transports. The *reading* Z_uv additionally depends upon the actual F_r drift there, of complete finite range O(r), the Wilson staples, the face's rooted path, and derivatives of the coefficients in their own links. All are in B(x,C(L+r)), not necessarily B(x,C L). The sum `s_x` is invariant under local gauge changes: the input certificate (6) is scalar, its two rooted adjoint color slots contract invariantly (H₀,g have color identity; the adjoint generators transform by conjugation and the fiber trace is invariant). The B term uses the color dot product. Since μ is gauge invariant, the face vectors and adapted vector fields in (7) transform in these same color slots under the root gauge and push forward under all other gauge changes; weighted divergence is equivariant. Thus the same contracted coefficients define a gauge scalar. One may take the equal finite point-group average of the actual B,Q_J, matching scores and residuals *together*, translating the chosen root prescription at each site; the half-trace is unchanged for the total original q. This gives a translation-compatible, point-group-scalar decomposition without treating any preferred tree order as physical.

For any local smooth O_y which reads none of the moved links, Haar IBP gives E[Z_uv O_y]=4β⁻¹ᐟ² E[F_v V_{h_u} O_y]=0 **exactly**. In particular E[s_x q_y]=E[s_x s_y]=0 beyond C(r+L); the analogous statement with x and y exchanged also holds. Drift-read support and derivative support are different, which matters for this conclusion. Let f=q−Eq, g=f−s, K_add(h)=Cov(f_x,s_y)+Cov(s_x,f_y)−Cov(s_x,s_y). Then C_f=C_g+K_add exactly, with both original cross terms and no PSD assertion for K_add. This kernel is supported in the stated ball and bounded by polyβ from deterministic sup norms. The R61 proper-hypercube relative angular test ψ has zero jets of degrees ≤3 at zero, so
```
 |a⁻² Σ_h K_add(h) ψ(a h)| ≤ C_F a² (1+r+L)^8 poly(β) = o(1).         (10)
```
Distances here are periodic shortest distances, r+L≪N, and compact-guard and original contact errors remain those of R61/R78. Equivalently use the initially symmetrized scalar decomposition. This genuinely pays the explicit score channel at *physical* normalization (with an actual strong source approximation). It does not make all covariances of the small residual summable: (1) is only a single-site L² bound.

For literal reconstruction at physical precision, the R95 exponentially weighted free-column bound also gives deterministically ||1_{d>D}Y||_HS≤C exp(−cD/β) by finite-degree hopping in Δ. With D=ceil(β² log(2+β)), replacing Y by 1_{d≤D}Y on both sides of (3) costs O(√J exp(−cD/β)) uniformly, hence superpolynomial after all fixed physical prices. The remaining *local* Q_{J,D} reads B(x,C(D+2J+1)) including all root paths of the middle polynomial. R95's equally local B_{x,D} has the same precision. Therefore q_r−s₀−B_{x,D}−Q_{J,D} is an explicit bounded complete-read representation, agreeing on Γ with the **same-history** quadratic residual with middle (I−H'²/C²)^J H'⁻¹ up to sp (never evaluate it off Γ). R78 restores unconditioned bounded gauge readings and the full scalar's two-source comparison in the existing order, with signed errors still superpoly. In (10) use the positive representative for IBP, not a fictitious signed conditional or true physical diffusion generator.

**What remains.** The complete remaining physical question is both the genuine interacting low-middle quadratic part and the far correlations/crosses of the score approximation errors; even a very small positive power of β is not a positive power of a. Exact conditional centering of the score is not an essential-sup estimate at fixed arbitrary held exterior for the Born insertion. The new canonical Wilson C15/C17/C18 suppliers at `20c81a7a584bd7bbb7f075150311114b44cb6b7f` (scope reviews blobs `171b1a48cb3d4e82fe48c56e48ed4478bcc4f795`, `1debe7a9a9be7b15e9ca7d644953a97f602ebcf6`, `9311135cdf78b4abf79a1744c67816c361e17ff3`) control a zero-mass fermion mixture, the positive valence-floor conditional tower, and a fixed-bare spatial pressure respectively; none provides the far strict-negative scalar cumulant or its physical a powers. No new G, no score or credit change.
