# Sharp lattice dual potential and actual fixed-cap subcritical core force threshold above the physical strong-action threshold

Signed /root/u10_sector. Deterministic new source. Uses actual c97ba659 exact Wilson midpoint kinetic, 07aeff5d exact odd divergence, b6589495 actual Wilson force, ae76 compact AP patch and true small-shell surgery acb215/3248, original bare index action 2π²/e. The scalar potential estimate below is new and has no Fourier cutoff loss. No physical charged force prevalence, low joint moment or score.

## 1. Actual compact lattice potential, sharp continuum coefficient plus a small explicit bounded-potential price

On ℤ⁴ let f be any compactly supported scalar, V≥0 a finitely supported potential, G_f²=Σ_{i,x}|f(x+e_i)−f(x)|². Then
  Σ_x V(x)|f(x)|² ≤ [ C_S ||V||_2+c_* ||V||∞ ] G_f²,                (1)
where C_S=3/(4π√6) is the sharp continuum dimension-four homogeneous Sobolev coefficient and c_*=1/4−1/π²+1/12<.232013. This is a weighted potential estimate, not an assertion of sharp Sobolev for an arbitrary discrete spike.

Proof via dual sources. Put λ(k)=Σ_i 4sin²(k_i/2), k∈[-π,π]^4. In one dimension
  1/[4sin²(t/2)]−1/t²=Σ_{m≠0}(t+2πm)^−2≤1/4−1/π²
for |t|≤π, with t=0 interpreted by limit. The partial fraction is the elementary derivative of the cotangent partial fraction (or from the even meromorphic periodized inverse squared function; normal convergence off poles and cancellation with csc² gives constant zero by large imaginary argument). Each ±m pair is convex in t and increasing for t≥0, so maximum at π. Equivalently (t²−λ_i≤(1/4−1/π²)t² λ_i); sum over i and use Σ_i k_i² λ_i≤|k|²λ. Thus λ^-1−|k|^-2≤1/4−1/π².

For arbitrary finitely supported lattice source u, let u_pc on ℝ⁴ equal u(x) on the disjoint centered unit cube at x. EXACT ||u_pc||_{4/3}=||u||_{ℓ^{4/3}}. Fourier transform is actual lattice periodic Fourier transform times χhat(k)=∏_i sinc(k_i/2). Plancherel and alias decomposition give the actual continuum inverse-Laplacian quadratic form with lattice multiplier
   W_pc(k)=Σ_{ℓ∈2πℤ⁴} |χhat(k+ℓ)|²/|k+ℓ|².
The nonprincipal terms are all nonnegative. For |t|≤π/2, sinc(t)≥1−t²/6≥0, so 1−sinc²(t)≤t²/3; product gives 1−|χhat(k)|²≤|k|²/12. Therefore λ^-1≤W_pc+c_* pointwise away from zero (integrable at zero d4). Consequently
  <u,(-Δ_lat)^−1u> ≤ <u_pc,(-Δ_cont)^−1u_pc>+c_*||u||²
                    ≤ C_S||u||_{4/3}²+c_*||u||².
The last is the exact dual sharp continuum Sobolev by continuum Fourier/Cauchy. Given u=V^1/2 z, ||z||₂=1, Hölder gives ||u||_{4/3}²≤||V||₂ and ||u||₂²≤||V||∞; duality over z and lattice kinetic Fourier Cauchy yields (1). All arguments compact/finite support, extend by approximating sources; no AP Fourier zero mode or torus uniform sharp constant needed. The actual scalar compact η|v| in ae76 is precisely on this zero-extended lattice, and its established cutoff loss (1+ε_C0)² still applies.

## 2. Actual Wilson constants at full original admission cap

Use exact notation of c97. δ=1/60, cδ=sqrt(1−δ²/4). True eδ=3δ/(2cδ)+(1+δ/(2cδ))3δ/4, kδ=(1+δ/(2cδ))/4, Vσ=√(8/3)|F_mid^σ|, W_2≤6δ², Vσ≤4δ. Exact Q≥I−L+O, L=eδ J+V+kδW2. Put v_max=4δ+kδ6δ². Then ||L||≤16eδ+v_max, ||O||≤12δ. For scalar τ≥−(16eδ+v_max+12δ), sqrt(1+τ)≥1+τ/2−(λ_s/2)τ² with
 λ_s=[1+sqrt(1−16eδ−v_max−12δ)]^-2.
As in c97, actual Γ-even L and Γ-odd O cancel the cross norm for chiral vectors, and arbitrary chiral low vector u with d=||Du||=o(G) contributes o(G²) on actual compact AP bounded-action patch (P_2≤CG). Therefore
 G² ≤ eδ G²+<Vσ+kδW2>+λ_s(||Lu||²+||Ou||²)+o(G²).
Choose the Young parameter t=8/5 rather than unoptimized 1:
 ||Lu||² ≤ (1+t)16eδ² G² + (1+1/t)v_max <Vσ+kδW2>.
The actual odd remainder of07aeff (3) gives
 ||(O−O0)u||²≤ a_o G²+b_o<W2>, 
 a_o=(3δ²/cδ)(24+6δ), b_o=6δ²/cδ.
Here O0 is literally the two-end average of the true fundamental Wilson link force (b658); NOT an arbitrary local chiral error.

If ||O0u||=o(G), the odd remainder itself is O(G) by ordinary actual bounded-action Sobolev (<W2>≤CG²), hence ||Ou||²≤a_o G²+b_o<W2>+o(G²). Thus
 κ G² ≤ μ < Vσ+k_eff W2> +o(G²),                                   (2)
with safe rounded uniform constants κ=.9198, μ=1.0588, k_eff=.2530.
For independent check, use eδ≤.037606,kδ≤.252084,v_max≤.067088,λ_s≤.53890,a_o≤.020085,b_o≤.001667. Then
 1−.037606−.53890·(1+8/5)·16·.037606²−.53890·.020085>.9198,
 1+.53890(1+5/8)·.067088<1.0588,
 1.0588·.252084+.53890·.001667 <1.0588·.2530.
These are elementary rational inequalities; square-root bounds follow by squaring positive denominators. No replacement of the native fixed cap by a shrinking cap or omission of odd residual. Constants rounded outward evaluated at largest permitted cap.

## 3. Both chiral near-zero states force actual fundamental energy above 7.05

On actual compact AP patch flat outside the core, with total fundamental E bounded and native δ above, put T=Σ r_adj²≤8E exactly (fundamental half-chord relation), fσ=||F_mid^σ||₂, so f_+²+f_-²≤T by actual a994 exact four-filter partition. For potential V_eff,σ=μ(Vσ+k_eff W2) actual local multiplication, true ∑ W2=T, W2∞≤6δ² gives
 ||V_eff,σ||₂ ≤ μ[√(8/3) fσ+k_eff√6 δ√T],
 ||V_eff,σ||∞ ≤ U=μ(4δ+6 k_eff δ²) < .071034.
Let u be normalized genuinely chiral low vector with d=o(R^-1), G≥c/(C0 R), so d=o(G) on compact AP patch with side C0 R. Apply (1) to actual η|u| (η genuine logarithmic cutoff equal 1 on curvature support, zero near common lift boundary). Actual ae76 ∥grad η|u|∥≤(1+ε_C0)G, ε_C0→0 by fixed C0 large, same bounded-action AP scalar estimate. From (2), both chiral nearzero states with actual O0 small imply
  [κ/(1+ε_C0)² − c_* U]/C_S ≤ μ[√(8/3) fσ+k_eff√6δ√T]+o(1).
Sum σ and use f_++f_-≤√(2T). If cutoff loss tends to zero, necessary E is at least
   (1/8) { 2(κ−c_* U)/
    [ C_S μ(√(16/3)+2 k_eff√6δ)] }².                               (3)
At δ=1/60 this exceeds 7.05 (using C_S<.097463,c_*<.232013,U<.071034 and denominator μ(... )<2.467067 gives >7.0568). Exact physical strong bare action threshold is 32π²/45<7.019, not the reference x_N slope. Choose e.g. E_*=7.035 strictly between; choose FIXED C0 so logarithmic cutoff loss reduces (3) by less than .01, and take R large after C0. No varying torus constant or cutoff estimate after data. This proves contradiction for E<E_* plus BOTH chiral low states and actual force-small condition. It improves the former unconditional fixed-cap energy about4.24 (a994) only on this force-small class.

## 4. Actual localized charged zero implies original force event at full native cap, given real shell

Suppose on original admitted raw U a normalized chiral zero has tail o(1) outside a core radius R (can use whole zero space trace condition). A true bounded-factor thick shell has total FUNDAMENTAL action o(1), and total action inside shell <E_*−fixed margin, actual full fixed native admission cap everywhere. Use independently proved acb215/3248 small-total-shell gauge and actual cutoff to construct a genuine compact AP patch W, same oriented links in the interior, flat outside the shell, shell action o(1) and same true native admission (inside keep raw, cutoff shell curvature o(1)). The compact period chosen C0 R with fixed C0 above. No global smooth core or shrinking raw cap required; arbitrary common exterior of original U discarded only beyond physical cutoff. Genuine overlap gap locality plus cutoff of original zero with support in unchanged interior gives an approximate normalized σ vector d=o(R^-1) exactly as ae76/0f3a (operator comparison away from changed shell exponential, derivative cutoff on tiny leakage). The original global index action bound on THIS auxiliary compact untwisted W is ≥2π²/e>7.2 for nonzero native index. Its actual E<E_* implies index0. Hence true native GW height pairing yields normalized low chiral vectors in both signs: if exact kernel nonempty, index0 balances their dimensions; otherwise actual minimum positive height from Rayleigh quotient pairs between both chiralities. Both have d=o(R^-1), and AP anchored G≥c/(C0 R). No inference from global index of original raw U to local topology needed.

Assume contrary actual true original fundamental force energy on core+shell hull is o(R^-2). In unchanged interior with full incident plaquette reads, actual W force equals original U force, so the O0 multiplication sup² there is o(R^-2). For modified shell plus a fixed genuine margin, actual W force ℓ²²≤C times its true shell curvature energy o(1) by literal six-plaquette formula. Uniform cap bounds its sup, so O0 shell ℓ⁴²=o(1). Actual AP anchored Sobolev gives ||uσ||₄²≤C Gσ² for both genuine paired low vectors. Thus
 ||O0 uσ||² ≤ o(R^-2)||uσ||² + o(1)||uσ||₄² =o(Gσ²).
This pays precisely the additional class of (2) without assuming force small globally on arbitrary exterior. Equation (3) now contradicts E<E_* with fixed margin. Therefore the actual original force sum over true core+shell hull must be ≥c/R² for sufficiently late members of this declared compact small-shell/localized class. This holds at the FULL original admitted cap δ≤1/60, not only weak δ→0. No assumed local index of original core. Shell total o(1) and actual localized zero are real hypotheses; arbitrary thermal large shell not covered.

Combining with actual a853 near-micro small-total-shell occurrence and bdb high-action local leverage bound could reduce localized fixed-cap near-micro cores to this positive force event, if all same actual scales and deterministic halo/strong threshold hypotheses align. Actual b625 adaptive paired-volume force bound then controls high native inverse part without microscopic placement, but true low joint L_R(b) still unpaid and strict collar condition must be retained. No full charged pressure suppression or U10/U1 score.
