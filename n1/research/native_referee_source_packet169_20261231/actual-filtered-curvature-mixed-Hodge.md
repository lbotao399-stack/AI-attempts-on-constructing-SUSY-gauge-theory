# Actual covariantly filtered curvature: mixed Hodge and cubic replacement, December 31

Use actual weak raw SU(2) F and improved commutator-energy note. Let Δ_A=Σ_i d_i*d_i positive covariant Laplacian and choose any componentwise filter S=(I+τΔ_A)^−1/2 (fixed τ>0) or fixed finite polynomial approximation which is a positive convex combination of finite covariant random-walk path averages, with S(0)=1. Define G_ij=S F_ij (orientation-dependent fixed such filters also permitted with comparable constants). G is not assumed actual plaquette curvature.

## 1. Basic actual filter bounds

Actual nearest-neighbor P_A=(1/8)Σ_i(T_i+T_i^-1) is ℓ∞ and ℓ² contraction by unitary transport, Δ_A=8(I−P_A). Subordination/binomial identity
 (I+τΔ_A)^−1/2=(1+8τ)^−1/2 Σ_{n≥0} b_n α^n P_A^n,
 b_n=binom(2n,n)/4^n, α=8τ/(1+8τ).
Coefficients positive and sum1. Finite truncations putting remaining mass at identity are finite positive path convex combinations, spectral multiplier approaches exact uniformly and equals 1 at λ=0. Thus ||G||∞≤η, ||∇G||₂≤||∇F||₂; exact filter ||G−F||₂≤√τ||∇F||₂ by scalar spectral inequality; finite convex path approximations likewise ≤Cτ||∇F|| by finite expected path length (geometric tail). No Fourier/gauge frame.

## 2. Mixed actual curvature commutator energy

The proof of Σ||[F_ij,F_kl]||²≤Cη||∇F||² applies with second field ψ=G_kl verbatim: exact [T_i,T_j]ψ=(e^{adF_ij}−1)T_jT_iψ, C=[F_ij,ψ], covariant bracket derivative bound η(||∇F||+||∇ψ||), same true integration by parts. Consequently
 Σ||[F_ij,G_kl]||²≤Cη||∇F||².
Moreover [G_i,G_j]=[F_i,F_j]+[G_i−F_i,G_j]+[F_i,G_j−F_j], difference norms bounded Cη||G−F||. Hence Σ||[G_i,G_j]||²≤Cη||∇F||². Constants fixed τ,L,J or chosen polynomial degree, all same actual raw U.

Cubic scalar H(X)=Σ_{i<j,k}<X_ij,[X_ik,X_kj]>. By telescoping triple product replacing one F by G at a time, moving bracket onto other two slots if necessary, each term bounded ||G−F||₂ × one mixed commutator norm. Thus
 |Σ_x H(F)−Σ_x H(G)|≤C√η||∇F||².
This is a true comparison, not assuming G solves curvature Bianchi.

## 3. Exact actual Hodge on filtered field, with raw curvature in shift commutator

For G, exterior CAR identity remains
 ||dG||²+||d*G||²=||∇G||²+Σ_ij<G,c_j†c_i[T_j,T_i^-1]G>.
The shift commutator is literal raw F: (e^{ad(T_i^-1F_ij)}−1)T_i^-1T_j, NOT G. Repeat improved Hodge replacement with external X=G_jk, inner ψ=G_ik. Shifted raw curvature error paired by invariance with [G,G], and shifted inner argument error with [F,G]; exponential remainder moves skew adjoints onto external and inner, controlled mixed commutator products. All errors ≤C√η||∇F||². Main term uses ad F_ij, compare to ad G_ij using ||F−G||₂ times [G,G] norm, another C√η derivative price. Then exactly
 2Σ_x H(F)=||∇_A G||²−||d_A G||²−||d_A*G||²+E,
 |E|≤C√η||∇_A F||².
No false assumption filtered G is itself curvature, no independent selected law.

Combining actual global predictor cubic defect reduction gives
 Σcoarse r(Q)²−Σfine r(U)²
 ≤−V+σ²||∇G||²−σ²||dG||²−σ²||d*G||²+C√η||∇F||².
Sharp covariant actual variance vs filtered derivative and enough strict margin still separate. Flat sharp alias note and actual finite path lifting provide next step, no all-depth generic nonlinear energy theorem. Parent/B1 notified.