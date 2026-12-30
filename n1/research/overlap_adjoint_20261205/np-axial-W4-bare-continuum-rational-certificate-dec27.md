# Certified strict negative bare Ward W4 continuum-Brillouin integral

Research-only. No stationary conditional-coarse coefficient or total physical axial NLO claim. See np-axial-W4-Ward-P3-bare-contraction-dec27.md for exact Fock and literal bare gauge Gaussian graph. Verified independently by root Fock checker 90 fixtures and sign mutants (check_axial_W4_contraction_dec27.py blob4ad599832a77ee68aab625af8748dcac829d5803), and symbolic Clifford reduction check_axial_W4_scalar_clifford_dec27.py blob7e63bbff43f9702f4a5e6a203f344cc870f61391.

## 1. Exact scalar reduction

Use Γ=γ1γ2γ3γ4, ε1234=+, projected H_W sign S=Γ(n0+i n_iγ_i), where n0=w/ω, n_i=sin k_i/ω, w=3−Σ cos k_i, ω²=w²+Σ sin² k_i, P=(1+S)/2,Q=1−P. At p=0 the occupied P0=P_−, and bare B_+=iP_+∂_1P0 P_−=−P_+γ1P_−/2, Frobenius norm squared 1/2. For momentum k and bond ν, V_ν=Γ(c_νγ_ν−i t_ν), c_ν=cos(k_ν/2), t_ν=sin(k_ν/2). Exact graph from sign derivative has C(0,k)=P_+ V_ν P/(1+ω), C(k,0)=Q V_ν P_−/(1+ω) stripped color. B_−(k)=−i P∂_1P Q. After color generator Σ B_a²=−C_A and graph double contraction minus sign, the projected Ward W4 coefficient integrand is C_A Σ_ν T_ν/[hat k²(1+ω)²], where hat k²=4Σ sin²(k_i/2), and

 T_ν = i tr(P_− γ1 P_+ V_ν P ∂_1P Q V_ν P_−).

This includes the factor from dividing by norm B_+²=1/2, cancelling the 1/2 of B_+†. Since S²=I and S∂S+∂S S=0, P∂P Q=(∂S+S∂S)/4. Let d0=∂_1 n0,d_i=∂_1 n_i; A=d0 n1−d1 n0. Direct Clifford expansion of the displayed trace gives

 T_1 = ½[A+(c_1²−t_1²)d1+2c_1 t_1 d0],

 T_ν = ½[(t_ν²−c_ν²)A−d1+2c_ν t_ν(d_ν n1−d1 n_ν)] for ν≠1.

For example these follow by expanding Γ in the two vertices, anticommuting Γ through each γ, and using trace of odd products zero, tr(γ_iγ_j)=4δ_ij and tr(γ_iγ_jγ_kγ_l)=4(δ_ijδ_kl−δ_ikδ_jl+δ_ilδ_jk); chirality trace terms vanish in this diagonal μ projection after repeated indices. Independent root exact symbolic Clifford checker verifies the full simplified expression below modulo the exact trigonometric and ω² relations. Direct finite-grid scalar sum matches full 4×4 matrix at p=0 for N=4,6,8,16,32 to <6×10^-15.

Put x_i=sin²(k_i/2), c=cos k_1=1−2x1, s²=sin²k1=4x1(1−x1), u=2(x2+x3+x4), P_s=x2x3+x2x4+x3x4. Then ω²=1+4x1 u+8P_s (from exact Wilson square), w=u−c, ω'=sin k1·u/ω. Consequently

 d0 n1−d1 n0=(1−u c)/ω²,
 d_ν n1−d1 n_ν=−c sin k_ν/ω² for ν≠1,
 d1=c/ω−s²u/ω³, d0=sin k1(1/ω−wu/ω³).

Sum the first T and the other three, using Σ_{ν≠1}cos kν=3−u and Σ_{ν≠1} sin²kν=2u−4Σ_{i>1}x_i². This gives exactly

 L(k)=Σ T_ν=½[(u−2−8cP_s)/ω²+(1−3c)/ω−s²u(u−3)/ω³].

Thus scalar SU2 projection R(k)=2 L(k)/[4Σ x_i(1+ω)²]. Positive integrand possible near far Brillouin corners: do not assert pointwise negativity. Integrable at origin as O(|k|^-2) because ω≥1 and L bounded. All coordinate reflections preserve R. Normalized full Brillouin integral (2π)^−4∫_{[-π,π]^4} R(k) dk equals the ordinary integral over t∈[0,1]^4 of R(πt). This equality fixes normalization of the certificate; no extra factor 16.

## 2. Pure exact rational/dyadic interval proof

Partition t cube into n^4 equal boxes. On endpoints x_i=(1−cos π t_i)/2 monotone on [0,1]. For endpoints i/n strictly between 0 and 1, exact π enclosure from Machin 16 atan(1/5)−4 atan(1/239), alternating 40-term rational partial sums and next term bounds; then rational cosine Taylor 30 terms with next term sign bound. Alternating remainder valid because terms beyond truncation decrease (argument≤22/7, factorial dominates); endpoint0,1 exact. Cos decrements on [0,π]; interior upper angle below π, so lower/upper x bounds obtained from opposite cosine endpoints. All endpoint arithmetic exact Fraction.

Represent every interval as [integer lower, integer upper]/D, D=2^60. Convert rational x endpoint bounds by exact floor/ceil. Addition/subtraction exact; products compute min/max all endpoint integer products, divide by D floor/ceil; quotient positive denominator computes min/max all endpoint ratios times D with exact integer floor/ceil; square handles intervals crossing zero; sqrt uses integer square root of endpoint times D with upper increment if nonsquare (lower squared≤value≤upper squared exactly). This is pure Python standard library integer/rational arithmetic, no floating interval dependencies. Decimal print is diagnostic only.

At unique cell containing k=0 the denominator lower is zero; L upper is strictly negative by interval calculation. Since true R is integrable and nonpositive on that cell away from origin, replacing its integral by zero is a rigorous upper bound. Every other cell denominator lower is positive, so integrate using the interval supremum upper. Sum all upper endpoint integers exactly and divide by D n^4; no rounding or quadrature remainder assumptions. For n16 pure dyadic exact upper = −48232935686319534653/75557863725914323419136 ≈−0.0006383575885798493, strictly negative; higher checks ongoing. This proves the literal bare complete Gaussian W4 projection has a nonzero negative continuum-Brillouin integral, not just a finite-grid suggestion.

## 3. Reproducible pure standard-library code

Run python3 checker.py 16 (or 24). No NumPy, mpmath, external sources or local data. The script's assert bound<0 is exact integer/rational sign check. The preceding algebra reduces matrix coefficient to this one scalar integral; root independent symbolic checker verifies that reduction.

The pure rational executable is `check_axial_W4_bare_continuum_interval_dec27.py` beside this note.

Scope: continuum integral here is Brillouin grid N→∞ at fixed **bare** overlap symbol and canonical zero-mode-deleted Feynman covariance, not a joint physical continuum limit or actual blocked stationary L fixed-point. It certifies W4 term by itself, not cancellation with W2/current/placement terms, not genuine nonperturbative response. No score or repo writes.

Independent root exact replay: grid 16 upper −48232935686319534653/75557863725914323419136, grid 24 upper −4284170069545351181/885443715538058477568; both negative. Verified the strict interior cosine-angle condition pihi*(n−1)/n<pilo by exact rational arithmetic for n=16,24. Independent symbolic Clifford checker verifies L as an exact polynomial identity modulo the exact Wilson ω² relation and half-angle square identities. No finite physical stationary current result.
