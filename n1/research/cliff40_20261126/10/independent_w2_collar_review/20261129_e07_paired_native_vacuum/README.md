# E07 true AP denominator: vacuum pairing and bipartite gain

Pins (file SHA-256):
- Native transfer equation (3), pinned source-transfer note, `2957edc0d24f105e3a76027259bd089a6a7ae08cb2b47fe95d146829b0970de3`; lines 7–35 give real spatial shifts, B, A, F, a=2κ. Lines 251–269 prove physical Gauss ordinary AP trace. The native phase uses N_s=N_t=6, κ=1/8, one-slice q=1296.
- `e07_AP_G1_augmented_positive_trace/README.md`, `71c7dffa4c8326929006319b903813582b1b62ee883ddf5e23c7b50cbf44326d`: X=K^{1/2} V K^{1/2}, Z=Tr_phys X^6=Tr_phys(HK), V=v_W F.
- `e07_AP_G1_three_body_trial_gram/README.md`, `eec01ee9c0187add1751e7a10eeafec9500ea9477a22f4686fc0ed9fbbcfec4e`: P=A/a, ||P||≤3 and exact ||P||_F²=1944 on every native link field. Each of six distinct neighbor blocks per site has Frobenius square (1/4)·2·3; all Ad links are real orthogonal.
- `e07_AP_G1_global_analytic_trial/README.md`, `682524462f23e9f8f1b1d42d32670a30394de8fd991adee26ff289f9f298359d`: det B≥(7/16)^108 from real bipartite hopping (Tr H_s²=6·1296), spatial Z_s=∫v_W>10^-1345 and same physical Z<10^382. Its directed verifier SHA256 `ce5776d35b3c2d3ea07a96111bc2eef07529901180d8b6b9ac6d5e1d62d8dfc1` was rerun.

## Exact vacuum matrix element and pairing

Let Ω be the unit angular-constant *empty* Fock vector. It is Gauss invariant and KΩ=Ω. In the actual orientation F=det B L Γ(M) L†, M=aB^-1, L is the exponential of pair annihilators and L† creates pairs. Unlike the filled state, L†Ω is a nontrivial squeezed vacuum. Since Γ(M) is positive and Γ(M)^{1/2}=Γ(M^{1/2}), its matrix element is:
  F00 = det B ||Γ(M^{1/2}) L† Ω||²
      = det B sqrt(det(I+J*J)),
  J = −M^{1/2} P† (M^{1/2})^T.
Indeed the exponent in L† is −(1/2)c†P†(c†)^T and the exterior-power action transforms its skew two-form by congruence. In the resulting exponent (1/2)c†J(c†)^T the 1/2 avoids counting each antisymmetric pair twice. A unitary skew Takagi factorization of J reduces the vector to a product over disjoint mode pairs of (1+s_i c_i†c_j†) applied to Ω. Its squared norm is ∏_pairs (1+s_i²). Each s_i occurs twice in det(I+J*J), proving exactly one square root. The finite tests below check 2- and 4-mode Pfaffian signs and this factor, including nonidentical diagonal M.

## Bipartite Frobenius gain

Let S be the real parity diagonal of the even spatial torus, ±1 on even/odd sites. All actual spatial hop matrices go between sublattices; C0=I−B satisfies S C0 S=−C0, and S P† S=−P†. Because the shifts are adjoint-real, B,C0 are real symmetric, with spectrum x∈[−3/4,3/4] for C0. In a real eigenbasis of C0 let Pbar denote P†. Then
  ||J||_F² = a² Σ_{i,j} |Pbar_ij|² / ((1−x_i)(1−x_j)).
Parity pushes the eigenbasis to one with signs reversed and same |Pbar_ij|; average the original sum and the sign-flipped sum. Each averaged reciprocal factor is at least 1 by AM–GM:
  (1/2)[1/((1−x)(1−y)) + 1/((1+x)(1+y))]
      ≥ 1/sqrt((1−x²)(1−y²)) ≥ 1.
Thus ||J||_F²≥a²·1944=243/2, independent of gauge history. Also M≤I by eq. (2), so ||J||≤3. On 0≤t≤9 the concave log lies above the secant (t/9) log 10. Hence F00 ≥ det B·10^(||J||_F²/18) ≥ (7/16)^108 10^(27/4). No tensor pairing or sign has been dropped; normalized native angular heat stays intact.

## Certified lower chain (same denominator)

m=⟨Ω,XΩ⟩=∫v_W F00. By positive spectral Jensen Z≥⟨Ω,X^6Ω⟩≥m^6, so
  Z > (7/16)^648 ·10^(81/2)·10^(-8070) > 10^-8263.
The normalized projected empty channel also exceeds 10^-8645 using the pinned same-convention Z<10^382. This is a mathematical lower bound, not a measured thermal fraction. In comparison: the previous constant filled witness certified 10^-12752, and the obvious vacuum det-only bound certifies 10^-8303. The latter changes the channel from filled to empty; the additional **40.5 decades in the unrounded formula** come from retaining and lower bounding pairing (without bipartite pairing of the inverse weights the simple M≥I/7 bound gives only ~13.2 decades). None of these floors establishes G1/G2, target tail tolerance, or a continuum/low-temperature bound.

Replay: `python3 -I -B packet/verify.py`; exact fractions, graph parity and integer comparisons only.

