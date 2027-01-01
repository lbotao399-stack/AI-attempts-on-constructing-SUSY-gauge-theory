# Continuum SU(2) harmonic curvature sharp action-gap donor for coherent packets

Deterministic continuum R4 theorem, original normalization |T|²=−Tr(T²)/2 (unit quaternion generators, [u,v]=2u×v), |F|²=Σ_{i<j}|F_ij|², Wilson continuum action ½||F||₂². Distinct from actual lattice low-spinor action threshold. Useful for idea: if a true coherent coarse packet fails deterministic metric contraction because approximately Yang-Mills, its curvature itself may require substantial action. No discrete interpolation or actual probability/owner closure inferred.

## 1. Sharp elementary cubic curvature bound

Define K_ij=Σ_k[F_ik,F_kj], H=Σ_{i<j}<F_ij,K_ij>. For each unordered triple i<j<k, three pair contributions are equal up to common orientation sign (with F antisym); each absolute value ≤2 |F_ij||F_ik||F_jk| by SU2 cross product. Thus |2H|≤12 Σ_tri x_ij x_ik x_jk, x_ab=|F_ab|. Let A be symmetric 4×4 matrix with zero diagonal and off-diagonal x_ab. Trace A=0, Tr A²=2|F|², Tr A³=6 Σ_tri product. For real eigenvalues with sum0 and squared sum2s² (s=|F|), maximize cubic sum by Lagrange multipliers: nonzero s, extrema satisfy quadratic relation 3λ²=α+βλ so at most two distinct values. Multiplicities 1+3 give max 4/√6 s³; 2+2 gives zero; 3+1 opposite sign. Hence Σ_tri product≤2/(3√6) |F|³ and
 |2H|≤(8/√6)|F|³.

## 2. Exact refined Kato via exterior symbol projection

At a point let A=DF∈V⊗Λ² V⊗g. Exterior alternation w(A)=Σ e_i∧A_i=d_A F and contraction c(A)=Σι_i A_i=−d_A*F. Their adjoints satisfy w w*=3I, c c*=3I, and w c*=0 in four dimensions. Thus orthogonal complement of joint kernel has squared A norm (|dF|²+|d*F|²)/3. For any unit ξ, the complement projection of ξ⊗F has squared norm [|ξ∧F|²+|ι_ξF|²]/3=|F|²/3, so kernel projection norm²=2|F|²/3. Directional derivative of |F| is <DF,ξ⊗F>/|F|. Taking ξ supremum gives
 |∇|F|| ≤√(2/3)|DF|+(1/3)(|d_AF|²+|d_A*F|²)^{1/2}.
In exact harmonic curvature d_A F=d_A*F=0, obtain |∇|F||²≤(2/3)|DF|². At F=0 use usual Lipschitz extension/distribution. No scalar-only curvature assumption; bundle color factor carried by orthogonal maps.

## 3. Gap and robust localized counterpart

Smooth actual Yang–Mills on R4 has d_AF=0 and d_A*F=0. Continuum exact Hodge identity 2∫H=||DF||² (assuming integration valid). Sharp scalar 4D Sobolev ||u||_4²≤(3/(4π√6))||∇u||² (usual Aubin–Talenti constant). By §1 and Hölder, |2∫H|≤(8/√6)||F||₂ ||F||_4²; by §2 and Sobolev, ||F||_4²≤(3/(4π√6))(2/3)||DF||². Combined
 ||DF||² ≤ (2/(3π))||F||₂ ||DF||².
Thus nonzero finite-action Yang–Mills curvature requires ||F||₂≥3π/2, continuum Wilson action ≥9π²/8. This exceeds earlier localized adjoint Dirac spinor threshold 8π²/9.

No need assume DF globally L² for the gap: use smooth radial χ_R cutoffs tending1 on expanding balls, |dχ_R|≤C/R. Multiply actual YM Weitzenböck D²F=−2K by χ²F, integrate:
 ||D(χF)||²=2∫χ² H+||dχ F||².
Apply §1 with χ²H, Hölder ||F||₂ ||χF||_4². Refined Kato gives ||∇(χ|F|)||₂≤√(2/3)||D(χF)||₂+C||dχ F||₂. If ||F||₂<3π/2 choose Young tolerance small and absorb, obtaining ||D(χF)||²≤C||dχ F||²→0 because F finite L². Hence DF=0, finite action implies F=0 on R4. At exact threshold no strict statement.

For approximate local packet, §2 provides explicit error from d_AF,d_A*F plus actual cutoff; if these are small relative DF and packet boundaries paid, same threshold holds up to small error for nontrivial near-harmonic coherent curvature. But true discrete raw multiplicative Bianchi, actual coarse curvature interpolation and boundary/owner capture must be proven. Not asserting arbitrary weak predictor histories near-stationary, nor connecting this threshold to actual stochastic hard action MGF. Parent notified; peer requested. No U score.