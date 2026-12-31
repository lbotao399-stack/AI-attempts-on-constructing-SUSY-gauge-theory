# Actual adaptive subcritical-box localized native rank cap

Combine the dual-reviewed original deterministic directional mass profile source with U13's exact old-paired constrained determinant extension (U13-actual-old-paired-weighted-local-directional-mass-compressed-inverse-density-tail-dec31.md). This bounds the rank of strongly localized subspaces even when the box is selected after seeing the actual history, without assuming overall native rank or diffuseness. It does not suppress one localized quaternion line.

Fix the original positive residual m=aρ, fixed physical torus period, and fixed literal complete paired even old read I, with positive F_I, T of complex row count 2k, K_I=K−KT†(TKT†)^−1TK on F_I>0. Same physical law throughout. The directionally augmented source has deterministic profile R and target t=(Q_N|R|)^−1/2, actual profile bootstrap and fixed-retained terminal hypotheses as in the reviewed source. Q_N is subpower (polynomial depth suffices here). For |R|≈a^{-b}, fixed 0<b<2, the exact positive bound is
E_m[F_I exp(L_R X_R/4)]≤C_I,
X_R=m² Tr(P_R K_I†K_I), L_R=log(1+2t/m).
The old constrained inverse satisfies ||m K_I||≤1, and F_I=0 contributes zero. Actual residual logρ^-1=o(log a^-1), hence L_R ≥ (1−b/2−o(1)) log a^-1 uniformly in a deterministic family of comparable-size boxes.

Cover the physical lattice by a bounded number of shifted deterministic grids of raw side length comparable to a^{-b/4}; use comparable enlarged boxes so every translated cube of side ≤a^{-b/4} lies in a catalogue box. Count ≤C_b a^{-(4−b)}. This does not condition the directional source on any adaptive center. Weighted Markov and sum, with a fixed threshold S_b>4(4−b)/(1−b/2), give
E_m[F_I 1_{∃ catalogue R:X_R>S_b}]≤ C exp(−c_b log a^-1).
Explicitly c_b may be any positive number smaller than S_b(1−b/2)/4−(4−b). Rapid relative to any fixed inverse residual power. The entropy is genuinely paid by the chosen threshold; no such conclusion at arbitrary tiny threshold.

Now take any adaptive subspace L≤E_U, where E_U is native whole-height projection c≤Cm (including exact zero). Suppose L is strongly localized in a translated cube, i.e. ||(I−P_R)|_L||≤ε for a catalogue superset R, with ε<c_C/2 for fixed c_C>0. The rank update Δ=K_I−K has rank≤2k, so L_0=L∩ker Δ has dim≥dim L−2k. On L_0, K_Iv=Kv. Native actual overlap spectral formula gives m|K|≥c_C E_U for c≤Cm, e.g. for late m small use c_C=(1/2)(1+C²)^−1/2; exact zero has |K|=1/m. For every unit v∈L_0,
||m K_I P_R v||≥||m K_I v||−||mK_I(I−P_R)v||≥c_C−ε.
Summing over an orthonormal basis and extending to the full Hilbert space,
X_R=||m K_I P_R||HS²≥(c_C−ε)²(dim L−2k).
Consequently on the complement of the weighted-rapid bad catalogue event, every adaptive strongly localized L in any such cube satisfies dim L≤2k+S_b/(c_C−ε)². No rank factor from number of heights, no spectral adaptation in pressure source, and no commutation of P_R with K_I. Γ/J paired rank may be counted in complex dimensions with factor two only when L_0 is symmetry compatible; the complex bound suffices. The same argument applies to a larger localization region contained in a catalogue box, not arbitrary unstructured regions of the same cardinality.

If only trace leakage is known, Tr L(I−P_R)≤η dim L, choose a spectral subspace of L P_R L with eigenvalues≥1−ε². It has dimension≥(1−η/ε²) dim L and uniform leakage≤ε; for η<ε²/2 the same fixed rank cap follows with factor at most two. This is an actual useful adaptive rank restriction for localized hybrid chart candidates, not a proof that localized mass is absent or that every near-mass subspace splits. No new arbitrary projected source, mass gap, or score.

Stronger trace conclusion (no localization hypothesis): Q is the orthogonal projector onto (ran Δ)^⊥. Then Q K P_R=Q K_I P_R, while m²||(I−Q) K P_R||HS²≤rank Δ≤2k using ||mK||≤1 and rank(I−Q). Therefore
c_C² Tr(P_R E_U)≤ m²||K P_R||HS²≤X_R+2k.
On the complement of the same weighted-rapid catalogue event, every translated subcritical cube has actual native low spectral trace ≤c_C^-2(S_b+2k). This is the stronger uniform local mass bound and implies the localized rank bound, including trace leakage, immediately by summing Tr(P_R L)≤Tr(P_R E_U). It allows arbitrary height/index mixing in E_U, no rank adaptation or extra source. E_U is fixed native whole-height projection; if a larger shell c≤CaB with B≫ρ is used, the lower constant scales ρ/B and is not uniform. No total global rank or local absence claim.
