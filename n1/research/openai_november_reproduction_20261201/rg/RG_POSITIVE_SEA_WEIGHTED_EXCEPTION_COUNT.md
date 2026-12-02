# Charge exceptional curvature by strength or rank, whichever is smaller

Let D_d and W be the positive-sea Wilson operator and covariant half-Laplacian. The previous Wilson-square expansion gives D_d*D_d ≥ d²+2W−v, where v is nonnegative site multiplication by a constant times the sum of nearby adjoint plaquette angles. For each mixed commutator term use the finite-hop expansion and 2|a b|≤|a|²+|b|² with the defect magnitude as a common weight at the intermediate site. Relocate the weighted site norms over the finitely many neighbor offsets. Spin/color multiplicity is absorbed in a fixed constant.

Let s≥1/N and L_s=log(2+s^−2), s≤1. Then

    #{σ(D_d)≤s} ≤ C[Vs⁴+1+Σ_x min(1,L_s v(x)²)].

Proof: discard an arbitrary set S of sites by rank at cost ≤12|S|. On the orthogonal complement of eigenvalues of 2W below 2s² the active kinetic form obeys 2W−s² ≥ (2W+s²)/3, since λ≥2s² implies 3(λ−s²)≥λ+s². The removed free count is ≤C(Vs⁴+1) by scalar heat domination. Set H=2W+s², v'=v off S, zero on S. Min–max gives the remaining count bounded by the number of eigenvalues of H^−1/2 v'H^−1/2 ≥1/3. Its squared trace bound is at most 9 Σ_x v'(x)² tr(H^−2)_(xx), by symmetry and AM–GM in the two site weights. The periodic scalar heat kernel yields tr(H^−2)_(xx)≤C[L_s+1/(Vs⁴)]≤C'L_s for s≥1/N. Optimize the choice of S site by site.

Unlike requiring all but O(Vd⁴) plaquette angles to be at most d², this bound pays a strength-squared cost on weak sites and at most fixed rank on each strong site. It yields no O(Vd⁴) bound on the actual positive sea at d≈1/β: even low Wilson action of order V/β gives only O(V log β/β) from its defect term, which is worse than the unconditional V/β² count there. Retain the minimum of both estimates and the earlier raw rank estimate. Defect prevalence, signed normalization and B08.3 remain unresolved.
