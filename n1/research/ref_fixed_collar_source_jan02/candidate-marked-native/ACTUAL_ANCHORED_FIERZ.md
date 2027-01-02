# Actual literal cubic breaking: anchored response and classical cancellation

Status: exact source-level mathematical result, independently checked finite algebra; native Lean replay pending. No continuum Ward, anomaly, physical composite normalization, score, or mass-gap claim. Same literal doubled-link variation as the earlier nonzero finite detector packet. The cancellation below applies to the **constant external symbol**, not the full lattice cubic operator.

## 1. Actual source and uniform anchored derivative

Use Paper/Smooth.lean `hoppingSlope`, `hermitianSlope`, `overlapSlope`; Paper/Variation.lean `links_turn`, `pairSlope`; Paper/Supervariation.lean `turnField`, `response`; Paper/Step24.lean `breaking`. The derivative turns only the first raw link of the actual doubled fermion edge. Write H for the literal Hermitian Wilson operator (same AP cut), Γ for gammaFive, C for chargeConj, K for that Hermitian slope, x for the turned fermion site. Then M = C Γ DP_H[K] is precisely pairSlope. The homogeneous degree-three part of breaking is
$$
 X_{3,\alpha}(x)=-\sum_{\mu,a}\frac12\sum_{p,q} M_{\mu a,pq}\lambda_p\lambda_q
        \sum_s(\gamma_\mu)_{\alpha s}\lambda_{x,s,a}.
$$
Order is pair p,q followed by the turnField, with coefficient minus one-half. Spin and color slot order in the checker is the actual source order. No physical-current rescaling is included.

Set S=I−H²/256 and S'=−(HK+KH)/256. YM/CF/Operator/Series.lean defines P=(I+ H/16 Σ_k c_k S^k)/2, c_k=(2k choose k)/4^k. On the literal admitted band (Paper.Step02, YM.CF.Lat.band), ||H||≤13 and ||S||≤ρ=511/512. Bounds here are operator norms, not matrix entry or Hilbert-Schmidt norms. Since the literal Pauli adjoint generator has norm2 and the shift is an isometry, ||K||≤4, ||S'||≤13/32. Differentiation of the absolutely norm-convergent series on an open neighborhood (or the exact source projector_deriv) gives
$$
 DP_H[K]=\frac1{32}\sum_{k\ge0}c_k
 \left(KS^k+H\sum_{j=0}^{k-1}S^j S' S^{k-1-j}\right).      \tag{1}
$$
The inner sum is empty at k=0. The k-th term without c_k has operator norm at most (4ρ^k+(169/32)kρ^(k−1))/32.

S has propagation range2; K is supported on the two endpoints of the turned link (within radius1 of x); S' is anchored within radius2. Every intermediate index of each contributing matrix multiplication path in (1), as well as both endpoints, is within radius R_k=2k+3 in the fermion nearest-neighbor metric of x. The number of spin/color lattice slots in that radius is at most 12(4k+7)^4 even on a wrapped torus. For any a>0 with ρ exp(4a)<1, define the weighted total-entry seminorm
$$
 |M|_{a,x}=\sum_{p,q}|M_{pq}|\exp(a[d(p,x)+d(q,x)]).
$$
The onsite monomial CΓ does not change entry absolute values or spatial support. Equation (1) proves the uniform finite constant
$$
 C_{\rm der}=\sum_{k\ge0}\frac{[12(4k+7)^4]^2 e^{2a(2k+3)}}{32}
       (4ρ^k+(169/32)kρ^{k-1}).
$$
The k=0 second term is zero. In particular |M|_{a,x}≤C_der independent of the bare coupling, N and admitted gauge configuration. Multiplication by turnField and summation of the 12 choices of direction/color establishes a uniform weighted coefficient bound 6 C_der for each X_3, with no assumption on a physical mass gap. The source band concerns the finite Wilson regulator H only. Its weighted series tail is bounded by C exp(−c m) after k≥m, for any sufficiently small c>0.

## 2. Infinite flat real-space endpoint sums

This proof uses translations directly, not a momentum transform. Let T_i be the forward shift, L_i=I−(T_i+T_i*)/2 and D_i=(T_i−T_i*)/2. At flat gauge field,
$$
 H=Γ(-I+\sum L_i+\sum \gamma_iD_i),\quad
 H^2=I+2\sum_{i<j}L_iL_j.
$$
The latter follows from commuting shifts, the Clifford relations, and −D_i²=2L_i−L_i². Each L_i is positive; products commute, so H²≥I, and the earlier norm13 bound still holds. In particular ||S||≤255/256. The weighted anchored series extends to the infinite lattice with the same absolute convergence.

For translation-invariant kernels let H0, S0 denote the constant row sum. Then H0=−Γ, S0=255/256 I. The total endpoint sum of the anchored K is K0=Γγ_mu ad_a, where ad_a, in the actual color slots (c,b), equals −2 ε_{abc}. Hence S'0=−(H0K0+K0H0)/256=0. Summation of both endpoints of each term in (1) can be interchanged with the absolutely convergent k-series. Using f(s)=(1−s)^(-1/2)=Σ c_k s^k, f(S0)=16, the exact endpoint sum of DP is K0/2; the sum of pairSlope is
$$
 M_0=C\gamma_\mu\,ad_a/2.                                  \tag{2}
$$

Use the actual Paper gamma matrices (the checker lists the entries) and C^T=−C. The matrices Cγ_mu are symmetric. The cyclic spin tensor
$$
 \sum_\mu[(C\gamma_\mu)_{st}(\gamma_\mu)_{\alpha u}+
           (C\gamma_\mu)_{tu}(\gamma_\mu)_{\alpha s}+
           (C\gamma_\mu)_{us}(\gamma_\mu)_{\alpha t}]
$$
is exactly zero for every alpha,s,t,u (256 direct entries). Thus substituting a common 12-generator Grassmann letter at every site in X_3 cancels (2) exactly. The color epsilon signs and reordering of three odd letters give the displayed cyclic sum; repeated letters are zero. The independent exterior check enumerates 384 nonzero ordered summands and confirms every final coefficient vanishes. The actual finite AP cubic is not identically zero, as the earlier explicit detector proves.

## 3. Finite AP localization and exact first moments

Use a centered integer lift through x, taking the literal opposite AP cut in each axis. Let R be less than the nearest seam distance and the injectivity radius N/2. For each k with 2k+3<R, every anchored path in (1) agrees exactly with its infinite flat counterpart, with no seam hopping sign on the chosen chart. Both tails are bounded by C exp(−cR) after enlarging C by fixed constants; this is uniform over x and the actual distance R to the cut. At x=0, R=N/2−O(1), yielding C exp(−c'N). If the chosen anchor approaches a cut, use a centered AP chart obtained by the exact diagonal sign change, apply the same sign to external Grassmann coordinates, and measure the enlarged seam distance there. No assertion is made about a globally constant periodic field crossing an AP seam without that source pullback.

For precise first moments, a left endpoint coordinate p−x and right endpoint coordinate q−x are used in the same centered lift. For H the translation moments are H_L^j=−Γγ_j, H_R^j=Γγ_j; S has zero first moments since H0 anticommutes with either H moment. With d=δ_{j,mu}, summing the **two directed slope entries** gives
$$
 K_L^j=d Γ(I+\gamma_\mu)ad_a/2,\quad
 K_R^j=d Γ(−I+\gamma_\mu)ad_a/2.
$$
This uses skew transpose of the real adjoint generator, and the reverse hopping sign in K. From S'=−(HK+KH)/256 and the product moment rule,
$$
 S'_L{}^j=−(\gamma_j\gamma_\mu-dI)ad_a/256,\quad
 S'_R{}^j=(\gamma_\mu\gamma_j-dI)ad_a/256.
$$
For example the left HK moment is H_L K0 + H0 K_L and the left KH moment is K_L H0. For multiplication by a translation-invariant S, its first moment is zero; the term S'0 itself vanishes. Therefore the first DP endpoint moment is K_L/2+64 H0 S'_L and respectively K_R/2+64 H0 S'_R, since f'(255/256)=2048. In particular the exact pairSlope moments are
$$
 M_L^j=C(d\gamma_\mu+\gamma_j\gamma_\mu)ad_a/4,\qquad
 M_R^j=C(d\gamma_\mu−\gamma_\mu\gamma_j)ad_a/4.             \tag{3}
$$
Full slot-spin-color transpose satisfies M_R=−M_L^T. The identities hold for the full infinite series by weighted absolute convergence, not an extrapolation from small k.

The independent real-space recurrence checker expands H2=2H as an integer Gaussian translation dictionary, K2=2K as the two literal anchored directional blocks, Sbar=1024 I−H2², Dbar=−(H2 K2+K2 H2). For k≤2 it directly convolves all anchored blocks of K2 Sbar^k + H2 Σ_l Sbar^l Dbar Sbar^(k−1−l), compares endpoint sums and first moments to the polynomial formulas, and reports 149 exact identities (4286 anchored blocks per direction at k=2). No division or spectral diagonalization is used. Separately, the first-jet checker enumerates the exterior monomials under a formal substitution λ_p=λ_0+a_latt Σ_j (p−x)_j ξ_j, where ξ_j are independent odd derivative generators. In the ordering base first, derivatives after base, X_3 has precisely 132 nonzero first-jet monomials per alpha. For alpha0 the monomial λ_(spin0,color0) λ_(spin2,color1) ξ_(direction0,spin0,color2) has coefficient +i times a_latt. This demonstrates that one power of the lattice length is generally sharp; an O(a_latt²) universal smooth-symbol claim is false.

For arbitrary external substitutions with each letter coefficient l1 norm ≤M_ext and site difference from x ≤a_latt L_ext d(p,x), the telescoping product bound from (1), (2) yields C a_latt L_ext M_ext² + C M_ext³ exp(−cR) for the cubic coefficient sum. The weighted moments supply the constants; this statement requires source substitutions to be smooth, not quantum state fields to be smooth.

## 4. Weak nonflat source in one measured local gauge chart

Consider the actual literal field, with raw plaquette operator chord ≤eps throughout a centered patch and the short doubled-link halo needed below. Paper.Wilson.loop_size gives fermion doubled-link plaquette chord≤4 eps. Gauge fix in this patch using the *actual field's* ordered coordinate paths starting at the turned anchor, with gauge transform at x equal to the identity. This is the measured axial gauge, not a replacement gauge configuration or a change of the stochastic law. For a fermion link in radius r, compare the ordered canonical path to its endpoint with the canonical path to its start followed by that link. Adjacent steps can be transposed using an elementary plaquette (including negative directions by conjugacy/inverse); immediate inverse steps cancel. Both paths have length≤r+1; the ordered rearrangement needs at most (2r+3)^2 transpositions and remains within the patch enlarged by one lattice step. Unitary telescoping yields chord≤4(2r+3)^2 eps for every transformed fermion link. The same globally defined gauge transformation on the centered patch is used for all k; outside it extend arbitrary site gauge values, and extend to raw fine sites consistently via Paper.Identities.links_gauge. Fixing the source anchor ensures the turned generator is unchanged. Use actual gauge covariance of pairSlope and the raw word as in ACTUAL_GAUGE_MARK; no average gauge replacement.

For a given k with support and required one-step halo in the patch, denote the resulting uniform local fundamental link chord by δ_k≤D(2k+5)^2 eps, with absolute D from the path bound. Paper.Index.adjoint_near gives adjoint operator chord at most 2δ_k. On the required support the compressed operator differences from flat satisfy
$$
 ||ΔH||≤16δ_k,\quad ||ΔK||≤8δ_k,\quad
 ||ΔS||≤13δ_k/8,\quad ||ΔS'||≤21δ_k/16.
$$
These are local compressed bounds, not global claims: H difference is at most the sum over four directions of two shift differences, each at most 2δ_k. K difference comes from one actual turned link and generator norm2. The quadratic differences use the one-link halo, ||H||≤13, ||K||≤4, and the two-factor product identity. Both the actual admitted field and the flat comparator obey the same regulator band. All intermediates in the anchored k-term remain inside its known radius. Insert local projections on either side of each differing factor (including the necessary halo for S and S') and telescope the products. Using both global slack bounds ρ, the k-term difference from flat has operator norm bounded by
$$
 \frac{δ_k}{32}\left[8ρ^k+
 (4(13/8)+16(13/32)+13(21/16)) kρ^{k-1}
 +13(13/32)(13/8)k(k-1)ρ^{k-2}\right].
$$
Terms with negative exponent but absent combinatorial factor are zero. The entry weighted bound follows from the same slot count as §1; the extra polynomial k² in δ_k is summable. Terms beyond the patch/cut are controlled by the independent uniform derivative tails from §1. Consequently the actual weak local pairSlope differs from flat in weighted total entry sum by C eps+C exp(−cR). No eps log² loss occurs in this summation. R is any actual radius supporting the path and halo comparisons below the seam/injectivity bound. For the original unflagged Lace all-face bound, centered R is proportional to N and eps is the original tame threshold, not a tunable independent noise.

The zeroth cubic symbol at an admitted measured weak field thus has coefficient sum at most C M_ext³(eps+exp(−cR)); with smooth transported external letters one gets
$$
 C[a_latt L_ext M_ext²+M_ext³(eps+\exp(-cR))].
$$
This is a local classical/covariant smooth external statement on the same actual source. The extensive finite operator cubic detector and its degree-three physical-gauge-weighted detector are completely consistent with it.

## 5. What this does not resolve

Uniform anchored exponential localization is a regulator band result, not a statement on the physical mass gap. A generic raw Grassmann word has no small site difference; one may not replace all quantum λ by a constant or differentiable external symbol. Nor may one use the cancellation to suppress arbitrary changed pail masks. The exact finite Ward relation in ACTUAL_FINITE_RENORMALIZATION still contains the actual chosen Z_F, Z_B and q, and beta-weighted linear response and all contacts. For the engineering scalar example q=a_latt^(-1/2) beta^(-1/2), Z_B=a_latt^(-3), Z_F=√beta a_latt^(-7/2), the finite Euclidean coefficients are z=1/4 and w=−1. A cubic treated as three classical λ_lat=a_latt^(3/2) λ_phys would carry q a_latt^(9/2) a_latt^(-4)=beta^(-1/2). This algebra does **not** establish that these Z are selected by the actual history, that the renormalized local quantum cubic is bounded, or that mixing into linear/strength current and simultaneous contact normalization vanish. Those require actual normalized composite estimates or a genuine Ward counterterm construction. All strict native receiver proofs and the full target gate remain open.

Reproduce the symbolic finite checks in this directory using the three verify_flat_*.py scripts and corresponding logs. Native module source pin: 986dd35e0c0c930b90b0cd5886fb066ff7126be0.
