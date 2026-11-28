# Native half-Wilson damping: integrated sign without a rough estimator
N36, m=1/2592, ordinary AP, original e06af0b4 β=4log36/K0, K0=1/1547934105600. Source row p is the native physical zero-spatial-momentum one-fermion clover section in OVERLAP.md, with exactly four fundamental-link irreps in every character component (checked eight literal leaf sets). Its one-link product Wilson eigenvalue is λ⁴, λ=k1/2/k0, K_n normalized original convolution. Keep full Fock/B dressing where present. G=v Fκ, R=K_n X−Y K_n remains the divided (not physical T) commutator, with X=LsrcG^-1,Y=G^-1Lsrc and u=λ^-4 p.

For every nonnegative gauge-invariant scalar φ with finite overlap and W_p(U)=||p(U)||², exact coherent ordering and selfadjointness give
 <φΩ,Ru>=(2κ)^(-1/2) ∫ φ [(λ^-4 K_n W_p)−<p,2κ B^-1 p>].
The gauge constraint does not spoil the following Markov Jensen step. Compute K_n as full independent one-link normalized Wilson convolution on physical fields, not a projection acting on one bare colored row. On the already Gauss-equivariant local section p and gauge-invariant W_p the physical projection is identity. Convolution is an average of full Fock vectors in a fixed canonical basis (equivariance proved by the central change of link variables), and hence
 K_n W_p ≥ ||K_n p||²=λ⁸ W_p.
Equivalently, the missing contribution is the exact covariance
 K_n W_p−λ⁸W_p = K_n[||p(V)−(K_np)(U)||²](U) ≥0,
and no assumption of physical link independence is used. Thus
 <φΩ,Ru> ≥ (2κ)^(-1/2) [λ⁴−(1−g)] ∫φ W_p,   g=m/(1+m)=1/2593.
This is an integrated bound for EVERY positive φ, including the exact natural half-Wilson damped test φ(U)=exp[-(β/2) Σ(1−Tr U_p/2)] on the full Haar domain. Supports that explicitly exclude rough configurations are allowed as gauges invariant measurable φ; if ∫φW_p>0, the same lower applies. It avoids the pointwise failure for K_nφ/φ in WEIGHTED.md by moving K_n onto the native source norm, then preserving the vector quadratic rather than bounding a scalar derivative.

Explicit numerical hard margin. SU2 scalar Haar density ∝sqrt(1−x²); set y=β(1−x). The Wilson expectation E[y] is at most (3/2)/(1−3/(4β)): denominator below from sqrt(1−y/(2β))≥1−y/(2β) and extending negative part, numerator above from sqrt≤1 and full Γ(5/2) integral. Hence 1−λ=E[y]/β≤2/β for β≥3, so λ⁴≥1−8/β. Physically β>2^44, and exact rational arithmetic establishes 2^-41 <10^-6 g. Consequently
 <φΩ,Ru> / [(2κ)^(-1/2) ∫φ W_p] > 0.999999/2593.
This lower is dimensionless and stays relative to the exact original Haar overlap of the damped source; it uses no modeled source temperature or raw sign replacement. At β comparable to 8/g the sign margin need not follow from this bound. If desired, use exact Γ and trivial character coefficients for a tighter threshold.

This resolves the integrated sign of the damped divided overlap, not ∫φ W_p's relative size under true Gibbs, nor the native physical spectral A. Actual [Tbar,Obar]=Tbar M R M Tbar still requires left/right damped vectors that can be realized with quantitatively bounded physical transfer range, together with matching Z. The bound leaves the other vector unchanged; both-side damping or beneficial spectral leverage are separate tasks. No Git.
