# E07 G1: full native V harmonic sufficient receiver

Scope: original N6, beta=8, m=0, AP Wilson–Majorana transfer with normalized Haar and physical Gauss projection. This is an algebraic sufficient condition, not a numerical native estimate or rubric promotion.

## Source pins

The following pinned source files were read; all paths end in README.md:

- e07_AP_G1_augmented_positive_trace: SHA-256 71c7dffa4c8326929006319b903813582b1b62ee883ddf5e23c7b50cbf44326d (V, X, R, H, Z and marked row).
- e07_AP_G1_full_Gauss_neighborhood: SHA-256 270d29899a807c90be554f5ee3ce647dcc8183e7480ecdd19bf976ee16139662 (true Fock Gaussian F=det B L Γ(M)L† with adjoint spatial hops in B,A and pairing retained).
- e07_AP_G1_true_singlet_band: SHA-256 b7c314b2a2a3b413b69e2be1b70fffd38acbda85f287b88b397fed101bad0d55 (original selector and normalized thresholds). Verified project pin #160 commit 90d404f565a8e6d8f1b1119b551abd1c22c5f3e7, selector subtree n1/research/cliff40_20261126/10/independent_w2_collar_review/native_seam_pair_2620/e07_band/, selector receipt Git blob 3232912ec753dd51ef0d25eff77bec50351eaad4. The other two local-source hashes are file SHA-256, not claimed published Git blobs.

## Ingredients and proof

Use X=K^(1/2) V K^(1/2), V=v_W Fκ, T=K^(1/2)X², R=VT and H=RR† on the original physical Hilbert space. The common raw normalizer is Z=Tr(HK)=Tr(X⁶). All trace bounds below are raw. No separate Pf division, new reference or projected denominator is used. Let P0 project to angular constants and Pvac to the gauge-constant Fock vacuum. Let B_op=PB−P0 (orthogonal selector complement). Write a=Tr[(P0−Pvac)H], b=Tr(B_op H). Existing gate: a≥10^-183 Z and b≤a/13824, implying the original G1 row threshold via the existing source lemma.

The angular projectors onto link irreps n=1 and n=2 are E_{e,1}, E_{e,2}. They commute with gauge closure (link Casimir/Peter–Weyl on both endpoints) and act trivially on Fock modes. On every joint link-label sector selected by B_op either at least one n=2 occurs or, if no n=2 occurs, at least six n=1 occur. Joint spectral comparison therefore gives B_op≤Σ_e(E_{e,2}+E_{e,1}/6). This counts a superset and is not an equality.

Let q be the unit quaternion of one active link and ξ the remaining spatial links. Write V(q,ξ)=exp(α S_e(q,ξ)) U_e(q,ξ) with S_e the sum of the four normalized fundamental plaquette traces through e. Their constant exponentials are included in U_e. Each trace is linear in q as a real quaternion (insertion of q or q^-1); S_e(−q,ξ)=−S_e(q,ξ), |S_e|≤4. We leave α as the coefficient in the literal spatial Wilson factor, not an independently normalized time-heat coupling. U_e includes the *entire* other spatial Wilson product and Fκ. It is even in q because the Fock coefficients B and A use adjoint hops. Hence the q-odd and q-even V factors are exactly sinh(α S_e) U_e and cosh(α S_e) U_e. No single-plaquette approximation is used.

For fixed ξ form Fock-valued operators A_i=∫q_i V(q,ξ)dq and M_ij=∫(q_i q_j−δij/4)V(q,ξ)dq; the first uses the odd part and the second the even part. Normalized S³ Haar gives E q_iq_j=δij/4 and E q_iq_jq_kq_l=(δijδkl+δikδjl+δilδjk)/24. Centered quadratic Gram is (δikδjl+δilδjk)/24−δijδkl/48, acting as 1/12 on symmetric traceless matrices. Thus angular projectors n=1 and n=2 reproduce with kernels 4(q·r) and 12(q·r)²−3, respectively. For any angular constant physical Fock vector ψ, squared norms after projection, conditional on ξ, are exactly 4 Σ_i||A_i ψ||² and 12 Σ_ij||M_ij ψ||², with Frobenius counting over all 16 matrix entries; there are nine independent traceless symmetric coordinates. These norm identities retain full-V interference.

Set ρ0=P0 X⁴ P0 = P0 TT† P0, since KP0=P0. The physical angular-constant subspace is the gauge-invariant Fock subspace, so compress the positive integrand as an operator on that subspace. Apply the previous equalities to each Hilbert–Schmidt column of P0T, sum nonnegative terms (Tonelli or finite cutoffs and monotone convergence), and use Σ_j |P0T e_j><P0T e_j|=ρ0. Therefore
```
||B_op V P0 T||_HS² ≤ U
U = Σ_e ∫dξ Tr_F{ρ0[(2/3) Σ_i A_i†A_i + 12 Σ_ij M_ij†M_ij]}.
```
Compression happens after X⁴: replacing ρ0 by (P0XP0)⁴ discards physical excursions and is not an identity. Gauge/lattice transitivity can collapse the edge sum only if the actual thermal density and all projections share the corresponding symmetry.

With a raw bound L≥||B_op V(1−P0)T||_HS² the full raw b≤(√U+√L)² by triangle in Hilbert–Schmidt norm. For example take L=||V||²Tr[(1−P0) K X⁴(1−P0)]; the exact identity inside the trace follows from cyclicity and commutation of K and P0. No cross term is set to zero. Given outward bounds a_lo, Z_hi, U_hi, L_hi, require a_lo≥10^-183 Z_hi and r=a_lo/13824−U_hi−L_hi≥0 with r²≥4U_hiL_hi. These rational inequalities suffice; failure is not proof of failure of the original G1 gate.

Replay `python3 -B -S packet/check.py`; no native data or fitted bounds are produced.
