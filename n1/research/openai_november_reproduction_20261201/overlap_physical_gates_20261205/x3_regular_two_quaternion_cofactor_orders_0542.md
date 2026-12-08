# X3: regular intermediate marked cubic from two quaternion-local positive cofactor orders

Use literal AP regular gauge histories, original β, p0 and Z0, and fixed opposite-chiral marks x,y. On a true regular band I=[a,b] write A_± for the positive inverse-weighted crossed-kernel singular operator from the preceding joint criterion (weights ρ_j per quaternion mode). At a site, A_±(z,z) is positive quaternion Hermitian on three quaternion dimensions (six complex Weyl-spin/color coordinates, and the site projection commutes with quaternion conjugation). Denote the quaternion elementary symmetric polynomials of a local positive matrix by q_k. Its complex spectrum is λ1,λ1,λ2,λ2,λ3,λ3; explicitly
    e3_complex(A)=8 λ1λ2λ3 + 2 Σ_{i≠j} λ_i² λ_j ≤ C q1(A) q2(A).
This automatically includes only groups with at least two distinct quaternion slots.

Fix one chirality and site, and write its true local spectral restriction as a quaternion row map L, so A=L*diag(ρ_j)L, j running over native quaternion slots in I. Put P_loc=L*L and M=L*diag(ρ_j²)L. For k=1,2 (also k=3), the Moore quaternion elementary Gram polynomial satisfies
    q_k(L*diag(w_j)L)=Σ_{|J|=k} c_{J,z} Π_{j∈J} w_j,   c_{J,z}≥0.
To verify: q_k is the sum of quaternion Hermitian principal minors of order k; each is homogeneous of degree k and affine in each w_j because its update is quaternion rank one. For positive definite Gram matrices the one-rank determinant lemma follows from the complex determinant update of rank two with identical quaternion-paired eigenvalues, taking the positive square root; continuity covers semidefinite Gram. The coefficient of a given k distinct slots is determined by restricting the matrix to those slots and setting their weights to one, so it is nonnegative. This avoids relying on a commutative determinant formula for rectangular quaternion matrices. Scalar Cauchy–Schwarz now gives
    q_k(A) ≤ sqrt(q_k(P_loc) q_k(M)).
In particular p0 times q_k(M) equals the positive native local cofactor
    C_{k,z,±}(U)=Σ_{|J|=k} c_{J,z} [Π_{j∈J}(1−σ_j²)] [Π_{j∉J}σ_j²],
where the final product includes all positive quaternion groups, not just the chosen window. Exactly k distinct true physical σ² factors cancel: no inverse pole remains on the regular off-diagonal source coefficient. This is not a replacement of the original signed cofactor.

For each literal endpoint e3(A) ≤ C sqrt(q1(P_loc)q2(P_loc) C1 C2)/p0. Therefore the naive three-inverse-floor bound can be replaced by
    (C/Z0) ∫_regular ρ_gauge [ q1(P_x) q2(P_x) C1,x C2,x · q1(P_y) q2(P_y) C1,y C2,y ]^(1/4).
Alternatively use the uniform local q(P) bounds and Hölder to obtain the product of the four genuine normalized first/second positive cofactor means to power 1/4. Retaining P factors gives a sharper joint target when the local ranks or occupancies are small. A single accidental quartet has q2=0 identically here, even when local chiral saturation fails. No phase, clock or literal mark is changed.

There is also a measurable exact auxiliary polynomial: on the regular stratum K_± is quaternion PSD and det_H(K_±)=p0 in the same normalized slot convention. Let W=(1−K_±)^(1/2) P_I 1_z P_I (1−K_±)^(1/2) of quaternion rank at most three. Then det_H(K_±+t W)=p0[1+Σ_{k=1}^3 t^k q_k(M)], as follows by the positive quaternion congruence and eigenvalues (or complex determinant square root). Its actual gauge integral restricted to regular fields has these exact cofactor means as coefficients, of degree at most 3. This is a possible native computation/estimate target, not a physical local mass insertion; do not extend the regular identity blindly to exact index imbalance, where a single chiral determinant may not reproduce p0. Exact mixed sources remain separate.

No sufficient original-law numerical or analytic control of C1,C2 or their joint projected factors is available; the result is a rigorous polynomial/moment reduction of the intermediate three-soft task, not an ambient estimate or score increase.
