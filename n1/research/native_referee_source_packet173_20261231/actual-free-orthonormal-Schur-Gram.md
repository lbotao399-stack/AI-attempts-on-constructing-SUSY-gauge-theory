# Actual all-depth FLAT orthonormal Schur: retained Gram denominator and uniform no-doubler symbol (Dec31)

Complements U13 actual one-step GW Schur and B1 uniform reference elliptic parametrix. Important distinction: original OccupiedBands j=4 v_M uses smooth **unmeasured comparison** column with θ_M=1/M, not necessarily orthonormalized actual composed row. True orthonormal Schur of actual smooth B_M row includes its Gram denominator. This note derives that denominator, exact composed scaling, uniform locality/ellipticity. Flat/coherent gauge only; actual nonlinear all-history perturbation and physical stochastic estimates separate.

## 1. Exact nested true row algebra and rational scaling

At fixed actual raw history let C_b be actual composed *observing* row (spin blind, real transport, wave scalar), G_b=C_b C_b† and O_b=G_b^-1/2 C_b on full row rank (raw rank/Gram positivity separately). For nested row C_{new}=C_step C_b, define B=G_new^-1/2 C_step G_b^1/2. Then O_new=B O_b and B B†=1 exactly by Gram. No assuming C coisometric. For normal GW fine D and orthonormal O, Schur inverse on retained coordinates equals O D^-1 O† when fine invertible and high block accretive; at otherwise singular keep exact Schur or regulator, no D^-1 used there without limit. Because D^-1+D^-†=2I and Γ commutes with spin-blind O, coarse Schur remains GW (including zeros by continuity). Rational scaling T=S[λI+(1−λ)S]^-1 with λ=1/L has inverse I+λ(S^-1−I) where invertible and denominator always strictly accretive (λ>0). For exact nested physical rows:
    T_new^-1−I = λ B(T_b^-1−I)B†.
Induct with T_1=D, product λ=1/M, obtain EXACT all-depth
    T_M^-1 = I+M^-1 O_M(D^-1−I)O_M†
on invertible finite fibers (low kernel continuation separately). This identity holds for the explicitly defined orthonormal Schur/scaling sequence; ordinary physical Gaussian *measured* kernel with contact d_M uses its specific θ_M instead, and smooth unmeasured graph comparison differs; do not identify all three without checking source convention. Actual scalar wave factors cancel in O_M after true positive Gram normalization. No conditional gauge division.

## 2. Actual composed free observing column

Use original smooth centered fourfold box row with each step fixed j=4, or measured j=1; actual free h_M(q)=∏_μ sin(M q_μ/2)/(M sin(q_μ/2)), centered phase for box or actual shifted offset possibly adds a unit-modulus Fourier phase. For varying ratios L_s powers of three, product centered digit factors telescopes EXACTLY to h_M for M=∏L_s, by telescoping sine identity (with removable zeros). Fixed j gives h_M^j, scales and wave scalar common. At chosen coarse p, fine aliases q_l=(p+2πl)/M centered. True normalized row Fourier coefficient in orthonormal retained coords is
    O_M(p,l)=phase_l h_M(q_l)^j /sqrt(A_M(p)),
    A_M(p)=Σ_l h_M(q_l)^{2j}.
All signs in coherent flat toron/AP fiber shift actual momenta and path phases; denominator absolute Gram real, bilinear holomorphic expression as written (h real on real q). j=1 A_M=1 exactly by discrete box coisometry. j=4 generally A_M≠1; treating it as 1 would falsely identify orthonormal Schur with original smooth unmeasured comparison. By original half-overlap free inverse D_1^-1−I=−i slash sin q/(ω(q)+k(q)), obtain
    T_M^-1=I−i slash v_M^eff,
    v_M^eff(p)=(1/(M A_M(p))) Σ_l h_M(q_l)^{2j} sin q_l/(ω(q_l)+k(q_l)).
Here k=−1+Σ(1−cos q), ω²=k²+sin·sin; same actual original Wilson germ. This is exact free symbol of the normalized composed Schur not classical stationary gauge graph. If using physical measured contact θ_M=2/(M+1) then replace 1/M by θ_M (j=1 A=1), still Mθ bounded[1,2].

## 3. Uniform Gram denominator on holomorphic strip

For centered real p_μ∈[−π,π], principal each 1d sine ratio ≥2/π, since M sin(p/(2M))≤|p|/2, and sin(p/2)≥|p|/π. Hence principal h≥(2/π)^4 and A_M≥(2/π)^{8j}>0 uniformly M. For j≥1 A_M≤Σ h²=1 (|h|≤1), equality for box j1. On common thin complex strip with p bounded real cube, actual alias ratios obey |h_M(q_l)|≤C∏(1+|l_μ|)^−1 exactly from denominator sine and finite zero component sum as Bands §2; sums of powers 2j uniformly holomorphic bounded, fixed derivatives on smaller strip by Cauchy. Inverse A_M uniformly holomorphic on thinner fixed strip because real lower bound and uniform first derivatives. Periodic p shifts only permute actual alias labels; h powers even and removable zeros, so continuations agree. No complex conjugate in analytic formula; real phase cancellation from O O* is taken before continuation.

## 4. Uniform bilinear pole cancellation, no doublers

Nonprincipal part u of v_eff uniformly bounded holomorphic on thin strip by original Bands §2 alias geometry: M^-1 cancels sin/(ω+k) growth at least nonzero alias, h powers absolute summable, A^-1 bounded. Principal q=p/M, set
    d=M sin q, D=M²(ω(q)+k(q)), B=h_M(q)^{2j}/A_M(p).
Then v_eff=u+B d/D, d·d=D(ω−k), all bilinear, and
    H=D(1+u·u)+2B d·u+B²(ω−k),
    T_M=(I+i slash v_eff)/(1+v_eff²)
        =[ D I + i slash(Du+B d) ]/H,
    f_M=T_M†T_M=1/(1+v_eff²)=D/H (real, analytically continued scalar).
At p=0, D=d=0, A_M=1 (h principal1 and nonprimary zeros), B=1, ω−k=2, so H=2. For real away from p0, H=D(1+|v_eff|²)≥D≥c|p|² by original Wilson ω+k≥½ hat q², hence uniform separation from0 on real compact outside fixed ball. Uniform analytic bounds/derivatives yield positive modulus on thinner common strip; all fixed Fourier polynomial/exponential smaller rate moments uniform M. For near0 D=½|p|²+O(|p|⁴) uniformly M; H=2+O(|p|²) by signed symmetries, so f_M=|p|²/4+O(|p|⁴). For p≠0 real D>0, f_M>0; hence unique zero at p=0, no doubler, and c ℓ≤f_M≤Cℓ uniformly coarse p, ℓ=Σ|e^{ip_i}−1|². T_M(0)=0 by actual analytic continuation. Periodic zero exactly retained in O_M (nonprincipal aliases h=0 at p0), high complement bare fine D positive accretive at fixed finite M off this zero; exact Schur with high inverse gives same limit at p0 without reconstructing missing pieces. In thermal AP shifted fibers if p0 absent, no issue. Thus literal normalized all-depth flat Schur symbol gives exact no-doubler and uniform analyticity/ellipticity at fixed COARSE scale. Applies to actual covariantized *reference* via B1 first/second difference parametrix with f_M Hessian coefficient 1/4 and uniform Fourier moments. Does not imply actual curved Schur T_M close to this covariant reference at uniform all-depth coefficient: raw row G_b^-1/2 stability and complementary inversion may accumulate, and physical stationary graph only degree-two match of unmeasured reference. No full U1 proof or score.
