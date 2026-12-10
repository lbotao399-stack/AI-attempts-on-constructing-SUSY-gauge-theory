# R118: volume-uniform relative Gaussian under simultaneous imaginary link shifts

D06 Issue #300 / PR #303, original Wilson–Majorana, human Renko6626, native Dot root; input c5a0efe50f2e144f13e988c85ecbed6ff0004178, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex. Same strict inner subpole (κ→1/8, r=2κ in a fixed compact interval), original spatial slice, original real AP seams. This is an input for the proposed original **site** joint character method. It proves a relative multiplier bound on an arbitrarily large *finite* touched link set, not a uniform bound of \(J\) itself, not an inverse-electric domain statement, not a hard estimate of two growing rational legs.

## 1. The actual complexified spatial multiplier and magnetic modulus

Use native all_slab_majorana_transfer.md e43f6139774cd87ca54f764fa8f9705667c8726c (4),(9),(11),(13),(14), R113 relative electric derivative 1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b, R114 fermion_cut_candidate114.md 2d7a5daf86fe543cfc5402acaba997f11c594f40, R117 flip117.md 2f262908c32852321d5754cd941755124641bc73. At each real spatial gauge configuration U write
\[
 J(U)=(v(U)\det B(U))^{1/2} L(A(U))\Gamma(Q(U)),\quad
 L(A)=e^{\mathfrak a(A)},\quad
 \mathfrak a(A)=-c^T A c/(2r),\quad
 Q=(r B^{-1})^{1/2}.
\]
As usual C=JJ*, not the charge matrix. The real B is the positive spin-scalar \(I-\kappa\sum_s(T_s+T_s^\dagger)\), A the pure pair antisymmetric given by the actual spatial adjoint transports. \(\Gamma\) is exterior power on the full Fock space. Scalar \(v\) is the actual spatial magnetic exponential. No gauge field or regulator is altered.

Choose arbitrary stored spatial links \(e\) and a skew unit-axis \(T_e\in\mathfrak{su}(2)\) with fundamental norm 1/2 (adjoint generator norm≤1). Put \(U_e(z)=\exp(z t_e T_e)U_e\) for real \(t_e\), zero on untouched links, and use z=i. Holomorphic definitions of inverse links are their true inverses, NOT their Hermitian adjoints off the real manifold; adjoint transports extend complex-orthogonally. Keep the real AP signs. Let \(S_1=\sum_e|t_e|\), \(S_2=\sum_e t_e^2\), \(t_*=\max_e|t_e|\) smaller than a fixed constant. All constants below are independent of the number and arrangement of touched links and volume. They may depend on a fixed compact κ interval, chosen for late cutoff. For example sufficiently late \(6\kappa e^{t_*}\le\rho<1\).

For any spatial plaquette p, its analytic half-trace \(q_p(z)\) is real for real z, including orientations and inverted link factors. Thus the first derivative \(i q'_p(0)\) is purely imaginary. Differentiating its four-factor product twice, for \(|z|\le1\),
\[
 |q_p''(z)|\le\left(\tfrac12\sum_{e\in p}|t_e|\right)^2
                   \exp(\tfrac12\sum_{e\in p}|t_e|).
\]
Use the repeated product rule and unitary real transports; inverse factors have the same derivative norm. Each occurrence is counted; noncollapsed periods give the usual four spatial incident faces per link. Integral Taylor on the imaginary segment yields
\[
 |\operatorname{Re}(q_p(i)-q_p(0))|
       \le C(\sum_{e\in p}|t_e|)^2.
\]
There is **no linear modulus** cost. In the actual magnetic exponential (fixed scalar factor in its action, absorbed in C), summing \((\sum_{e\in p}|t_e|)^2\le4\sum_{e\in p}t_e^2\) and using bounded incident-face multiplicity implies
\[
 |\operatorname{Re}\log(v(U^i)/v(U))|\le C\beta S_2.              \tag{1}
\]
Same bound for minus i and reciprocal. The analytic square root is the half exponential; no determinant or square-root branch of a complex real-part quantity is chosen.

## 2. Growing-link trace-nuclear bounds, no volume factor

Let subscript z denote the fields shifted by z on the segment to ±i, with \(U_0=U\). Each stored link changes just boundedly many spin-color blocks of B and A; the transport difference has norm≤\(C|t_e|\) by the exponential series, and the number of incident endpoints is fixed. Hence
\[
 \|B_z-B_0\|_1+\|A_z-A_0\|_1\le C S_1,\qquad
 \|I-B_z\|\le 6\kappa e^{t_*}\le \rho<1,\quad \|A_z\|\le C.
                                                               \tag{2}
\]
Here \(\|\cdot\|_1\) on one-particle matrices is trace/nuclear norm, not entry \(\ell^1\). This is a sum of fixed finite-rank perturbations, not operator norm times total dimension. All complex transports include true inverses and their same bounded blocks. The skew \(A_z^T=-A_z\) persists holomorphically; B remains invertible, with \(\log B_z, B_z^{\pm1/2}\) defined by absolutely convergent power series in \(S_z=I-B_z\) on the same disk. In particular determinant factor uses \(\exp(\operatorname{Tr}\log B_z/2)\), positive at U.

For any n≥1 the noncommuting telescoping power identity gives
\[
 \|S_z^n-S_0^n\|_1\le n\rho^{n-1}\|S_z-S_0\|_1
\]
by the two-sided nuclear ideal inequality. Summing the log series and both binomial series yields
\[
 |\operatorname{Tr}(\log B_z-\log B_0)|
     +\|Q_z-Q_0\|_1+\|Q_z^{-1}-Q_0^{-1}\|_1
       \le C S_1,\qquad
 \|Q_z^{\pm1}\|\le C.                                           \tag{3}
\]
The sum \(\sum_n |a_n|n\rho^{n-1}<\infty\) for each fixed holomorphic function is the only series cost. All bounds hold for both z=+i and −i. No assumption of commuting transported color matrices.

For invertible one-particle \(M\), \(\|\Gamma(M)\|=\max_{k}\prod_{j=1}^k s_j(M)\) (singular values in decreasing order, k=0 included). By the singular-value min-max inequality \(s_j(I+V)\le1+s_j(V)\), we have
\[
 \|\Gamma(M)\|\le \prod_{j}(1+s_j(M-I))
                 \le e^{\|M-I\|_1}.                            \tag{4}
\]
In particular apply to \(Q_0^{-1}Q_z\), \(Q_z Q_0^{-1}\) and inverses, whose differences from I have nuclear norm O(S₁) by (3). Their one-particle norms and inverse norms are uniformly bounded. This does not assert a volume-uniform bound for each \(\Gamma(Q_z)\) or for its determinant independently.

The CAR bilinear \(\mathfrak a(A)\) has full Fock norm≤\(C\|A\|_1\): a singular-value expansion of A makes it a sum of products of two linear annihilation operators of norms bounded by their vector norms, so sum the singular weights. Pure even annihilation bilinears commute even with overlapping modes (the CAR annihilator-algebra is exterior; their products commute without contractions). The exact conjugation by \(\Gamma(M)\) sends c to \(M^{-1}c\) in the chosen column convention, and so
\[
 \Gamma(M)L(A)\Gamma(M)^{-1}
       =L((M^{-1})^T A M^{-1}).                                \tag{5}
\]
This is finite full-Fock algebra, no projection on odd factors.

## 3. Both orientations of the relative ratio

For \(J_0^{-1}J_z\), remove the scalar ratio first. In the remaining product
\[
 \Gamma(Q_0)^{-1}L(A_0)^{-1}L(A_z)\Gamma(Q_z)
\]
combine the commuting pure-annihilation exponents to \(L(A_z-A_0)\). Conjugate by \(\Gamma(Q_0)^{-1}\), then multiply \(\Gamma(Q_0^{-1}Q_z)\). By (2),(3),(5), the conjugated exponent's nuclear cost is O(S₁), and (4) controls the exterior factor. The inverse orientation \(J_z^{-1}J_0\) works by swapping endpoints (all uniform bounds hold at complex z).

For \(J_zJ_0^{-1}\) the pure-annihilation exponents are instead separated by \(\Gamma(M)\), \(M=Q_zQ_0^{-1}\). Write
\[
 L(A_z)\Gamma(M)L(A_0)^{-1}
       =L(A_z-(M^{-1})^T A_0M^{-1})\Gamma(M).
\]
The nuclear norm of the new exponent is O(S₁). Indeed
\[
 A_0-(M^{-1})^TA_0M^{-1}
   =(I-(M^{-1})^T)A_0M^{-1}+A_0(I-M^{-1}),
\]
and \(\|M^{-1}-I\|_1\le C\|M-I\|_1\le C S_1\); use (2) for the bounded A₀. Then (4) applies again. The fourth orientation \(J_0J_z^{-1}\) follows by swapping endpoints. Including the analytic determinant ratio via (3) and magnetic half ratio via (1), at z=±i we have the actual pointwise estimate
\[
 \max\{\|J_0^{-1}J_z\|,\|J_z^{-1}J_0\|,
        \|J_zJ_0^{-1}\|,\|J_0J_z^{-1}\|\}
   \le \exp(C\beta S_2+C S_1).                                 \tag{6}
\]
All full Fock matrices here are at finite spatial volume; the estimate is uniform in that volume and in the touched roster, with fixed t_* small enough. Note that \(J\) includes the original magnetic/determinant scalar and the exact nilpotent holomorphic pair exponent. For the analytic extension \((J^*)_{\rm an}(U_z)\) of the adjoint multiplier on real links, Schwarz reflection in these real one-parameter link rotations gives \((J^*)_{\rm an}(U_z)=J(U_{\bar z})^\dagger\). Thus the same four relative ratio bounds hold for the analytic adjoint on ±i, by (6) and ordinary Hilbert adjoint. Away from imaginary shifts, real linear magnetic changes are not suppressed by (1); this is NOT a claim of the same quadratic bound for large real DtN jumps.

This estimates the actual growing-site imaginary relative coefficient with a fixed sup angle and a squared Wilson scalar budget, independently of the paths' total touched volume. It does not by itself bound the thermal imaginary translation of the wavefunction, the full K inverse-conjugate at the J-dressed placement, or its commutator row. A separate actual trace/character estimate at the site state, without swapping charged intermediate spectra through the physical trace, is required. Even a proved such site MGF must be connected to the growing-degree real DtN/weighted operator conjugation; no E14/H3/soft Ward, G, score, or D06 claim.


Finite replay: ImagShift118.lean under native Lean 4.36/mathlib `lake env lean -t0 -DwarningAsError=true` exit 0, eight finite algebra/scalar declarations (only standard propext/Classical.choice/Quot.sound or fewer, no sorryAx). `python3 -I -B r118_research/verify_imag_shift118.py` exit 0: 972 exact SU(2)-continued plaquette modulus/imaginary-sign checks, 120 noncommuting complete finite Fock exterior/relative-factor checks. Independent direct and differential proof review and exact checker accompany the note. These are finite checks, not formalization of all analytic norm estimates.
