# C04 candidate: full first-block overlap source polynomial on the determinant chart

Input assessment main a905311353a44b5a1f2ada90d032f6bf88018248 and literal C04 in n1/milestones/catalog.md. Use the actual adjoint overlap and plus precision-3C block in n1/research/overlap_adjoint_20261205/uv20_exact_blocking.md. The physical domain, original AP seam, fine collar and exact Haar fibers are unchanged; this is a bound on their pointwise fine-integration output before integrating remaining gauge or coarse Grassmann variables. It depends on the independent C01 fine gap, C02 weighted locality, and C03 rooted fine log-Pfaffian proof, not on a current ledger award. No Wilson Gaussian signs or measures are imported.

## 1. Exact conditional output, all fields and terms

Use distinct charge matrices \(C_f,C_c\) on the complete fine/coarse spaces. \(Q\) has coefficient \(1/9\) on each of the actual 81 transports to its root, preserves charge, and uses at most eight hops. Let \(Q^\sharp=Q^T\) on real coordinates and its algebraic transpose on the analytic complex chart. This equals the published reverse paths because parallel transport is orthogonal there, including its SO(3,C) continuation; it is not a complex Hermitian adjoint. The actual physical mean map \(J=Q/\sqrt3\) is unaltered. It gives each of 81 dimensionless fine spinors weight \(1/(9\sqrt3)=(3a)^{3/2}/(81a^{3/2})\). The original full fine lifted matrix and covariance mark are
\[
 L=D_m+Q^\sharp Q,\qquad G=L^{-1},\qquad A=C_fL,\qquad H=G C_f^{-1}=A^{-1}.
\]
Here \(H\) denotes the skew **inverse** only within this note; it is not the donor Wilson Hermitian kernel. The transpose identities imply \(A^T=-A\) and \(H^T=-H\) on the entire shared chart by the specified analytic continuation. The donor \(\mathrm{chir}\) and all spin/color components are fixed.

Let \(F\) stack the specified full fine source rows. Introduce independent left odd tags \(\eta\), with source \(\eta^TF\lambda\). In order \((\chi,\eta)\), set \(B=\binom{-3C_c J}{F}\). The full exponent before fine integration is \(\lambda^TA\lambda/2+(\chi,\eta)^TB\lambda+3\chi^TC_c\chi/2\). In particular, the offdiagonal factor is \(-3\chi^TC_cJ\lambda\), not a symmetrization with missing sign. Complete the square by replacing \(\lambda\) with \(\lambda-A^{-1}B^T(\chi,\eta)\) in the fine quadratic; Berezin translation has unit Jacobian. Keeping the known physical kernel normalization, the output at fixed fine \(U\) is exactly
\[
 3^{-6V_c}\operatorname{Pf}(C_f L)\exp
 \left\{\tfrac12\chi^T A_c\chi+\eta^T F M\chi+
                  \tfrac12\eta^TF H F^T\eta\right\},\quad
 A_c=3C_c(1-QGQ^\sharp),\quad M=\sqrt3 GQ^\sharp .
\tag{1}
\]
The same original gauge factor multiplies (1) inside every actual fiber. The scalar equals precisely the C03 scalar including its finite flat-vacuum constant if that constant is split out. It is not frozen, absolute-valued, or divided out of the coarsened physical density. The conditional fine mean is \(M\chi\); the centered fine field two-point covariance in current-first order is \(-H\). The plus sign of the left-source exponent is exactly because left odd tags anticommute with the fine variables. The coefficient of \(\eta_{i_1}\cdots\eta_{i_n}\) differs from the original ordered word \((f_{i_1}\lambda)\cdots(f_{i_n}\lambda)\) by \((-1)^{n(n-1)/2}\). Keep that known sign when reading the output as an ordered source word.

## 2. No coarse inverse; exact zero-mode and border transport

Every \(\chi\) variable remains; \(A_c\) may be singular. With \(A_0=C_f D_m\), the auxiliary block has \(A=A_0+3J^TC_cJ\). If \(A_0 v=0\), then \(v=A^{-1}3J^TC_c Jv\) and \(Jv\in\ker A_c\). If \(A_c w=0\), then \(v=A^{-1}3J^TC_c w\) satisfies \(Jv=w\) and \(A_0v=0\), giving exact inverse linear maps. This is an algebraic bijection, not a statement that every gauge field is invertible. In particular every physical kernel and all its saturation multiplicities are retained. The coefficient after complete coarse Berezin integration is, up to the fixed tag-to-ordered-word sign above, the same fixed fine scalar times
\[
 \operatorname{Pf}
 \begin{pmatrix} A_c&-M^TF^T\\ FM&FHF^T\end{pmatrix}
\tag{2}
\]
for the indicated even tag subset. Odd integrated parity vanishes. Direct fine/coarse integration in the other order uses the exactly normalized precision-3C kernel and returns the original coefficient of the same raw source row word. Thus (2) also transports all complementary minors on singular physical backgrounds where the zero-source Pfaffian vanishes. Neither \(A_c^{-1}\) nor \(D_m^{-1}\), nor division by either vacuum coefficient, is used. In the original Haar fiber, higher generated even degrees are still present.

## 3. Exterior norm: all finite sources, factorial-free

For full complex row vectors \(f_i\), let \(X\) have these rows. The exterior determinant pairing gives
\(\left|\det(XHX^T)\right|\le\|H\|^{2k}\det(XX^\dagger)\) for \(2k\) rows: the norm of the exterior product of rows and that of their transposes as columns both equal \(\sqrt{\det(XX^\dagger)}\), and \(\|\wedge^{2k} H\|\le\|H\|^{2k}\). Using the Pfaffian square identity and the Hermitian Gram inequality yields
\[
 |\operatorname{Pf}(XHX^T)|\le\|H\|^k\prod_{i=1}^{2k}\|f_i\|_2 .
\tag{3}
\]
All source contractions use this estimate, not an absolute count of Wick matchings. Taking weights \(u_j\ge0\), summing every even subset at \(\chi=0\) is bounded by \(\cosh(\sqrt{\|H\|}\sum_j u_j\|f_j\|_2)\) by the elementary symmetric polynomial bound. At nonzero formal \(\chi\), use the projective exterior norm of \(\chi\)-polynomials assigning a linear row \(v\chi\) the size \(h\|v\|_2\). The norm is submultiplicative by the infimum over row-word decompositions and decreases when such words cancel. In each Wick term first fix its contracted row subset: the full internal contraction of that subset is (3), while the remaining rows act on \(M\chi\). Sum over subsets. The ordered coefficient for \(n\) selected source rows is at most
\[
 (\sqrt{\|H\|}+h\|M\|)^n\prod_{i=1}^n\|f_i\|_2 .
\]
All finite-source coefficients on the left of (1), after retaining its explicit scalar and coarse density, are consequently bounded by
\[
 \exp\!\left[(\sqrt{\|H\|}+h\|M\|)\sum_j u_j\|f_j\|_2\right].
\tag{4}
\]
This applies to arbitrary finite numbers, degrees and orderings; no hidden dimension factor is imposed on the full fine row. The entire coarse density, if also included in that norm, has the explicit extensive factor \(\|e^{\chi^TA_c\chi/2}\|_h\le e^{6V_c h^2\|A_c\|}\): a singular-value expansion of the quadratic gives projective norm at most \(h^2\sum_j \sigma_j(A_c)/2\). This neither suppresses the coarse variables nor pretends that a source family of fixed density has total strength independent of volume. The shared complex constants below dominate all operator norms in (3)–(4) after at most the fixed spin-block Schur constants, using max row and column sums; with block operator norms in the network definition the domination is direct.

## 4. Rooted complete coarse/source kernels, same C03/C02 radius

Use the exact C03 connected-network series norm \(\|\cdot\|_{s,r}\) and its both-endpoint anchored version \(\|\cdot\|^\bullet_{s,r;e,a}\) for a fixed original link-generator label. The norm counts traversed edges with multiplicity and takes max site row and column sums. Each product concatenates networks at its shared endpoint and hence satisfies
\[
 \|XY\|\le\|X\|\|Y\|,\quad
 \|XY\|^\bullet\le\|X\|^\bullet\|Y\|+\|X\|\|Y\|^\bullet.
\tag{5}
\]
Anchored sums are over both free endpoints, with every occurrence of the chosen link charged and with coincident endpoints admitted. For rectangular \(Q\) kernels place coarse and fine endpoint labels at their *physical* root/site in the fine lattice graph. Coincident root and fine site is not a projection or a loss of labels.

With C03's \(R_s,G_s,K_H,K_E\), choose \(s>0\) as in that proof, sufficiently below the C02 propagator exponents. Let \(r_{02}=\min(1/12288,c_*/(4K_2))\) in the same finite set of link coordinates (take the stated C02 conversion factor if a different generator normalization is used), and take
\[
 r=\min\{r_{02},1,(2R_sK_H)^{-1},(2G_sK_E)^{-1}\}.
\tag{6}
\]
Use this one radius for both determinant and sources; any independent C03 shrink is applied to both. No extra source-dependent shrink enters (6). The full nonlinear lifted perturbation \(E=L(z)-L(0)\) has \(\|E\|,\|E\|^\bullet\le K_Er\) by C03's exact polarized overlap contour/local path expansions. The identity
\[
 G(z)=\sum_{k\ge0}(-G(0)E(z))^k G(0)
\]
converges absolutely in the same network norm, with \(\mathfrak g:=2G_s\) dominating \(\|G\|\), and \(\mathfrak g_\bullet:=G_s^2K_Er/(1-G_sK_Er)^2\) dominating every \(\|G\|^\bullet\). The latter follows by marking one of the \(k\) factors \(E\), summing the geometric derivative and overcounting multiple occurrences. The determinant uses the same \(E\) and precisely the same branch at its positive real base. The complex domain concerns fixed-background gauge coefficients, not a claim that the smooth gauge collar is holomorphic.

For \(Q,Q^\sharp\) use the exact source/average paths, not an averaged background. A product of at most eight link factors with three generators of norm at most \(c\) on each link has absolute power-series sum \(\le e^{24cr}\); coefficient terms have connected path length at most eight. Both row/column bounds are thus \(q=9e^{8s+24cr}\): a coarse row has at most 81 entries of scalar weight \(1/9\), and the corresponding fine row in the reverse matrix has one. A fixed marked link is in at most one cell, so the anchored both-endpoint count is also at most 81 paths of weight \(1/9\). The anchored norm is bounded by \(q_\bullet=9e^{8s}(e^{24cr}-1)\), including arbitrary multiplicity, noncommutativity at repeated links, and inverse transport order. These bounds apply to all original link variations of both endpoint averages.

Combining (1), (5) and the fixed charge matrices gives the explicit intrinsic kernel bounds
\[
\begin{array}{c|c|c}
 &\hbox{complete norm}&\hbox{any anchored norm}\\ \hline
 H &\mathfrak g&\mathfrak g_\bullet\\
 M &\sqrt3\,\mathfrak g q&\sqrt3(\mathfrak g_\bullet q+\mathfrak gq_\bullet)\\
 A_c&3+3q^2\mathfrak g&
 3(q^2\mathfrak g_\bullet+2q\mathfrak g q_\bullet).
\end{array}
\tag{7}
\]
The transposed mixed endpoint has the same max row/column bounds. \(F\) may be an arbitrary full finite row family for (1)–(4); for rooted localized estimates of a gauge-dependent spectator multiply (7) by its stated source row/path norms using (5), differentiating both rows in \(FHF^T\) and the row in \(FM\). For actual local polynomial source rows built from a fixed finite number of the original products one gets these path bounds directly by the same \(e^{3c Lr}\) argument, with the actual source coefficients and lengths. For a merely smooth nonanalytic additional test the intrinsic kernel is still analytic and the appropriate finite-order Leibniz estimate uses that test's supplied derivatives, not an assertion of analytic norms for arbitrary smooth functions. Weighted/local endpoint sums require exactly the bounded weighted endpoint density stated in the catalog. Fixed finite families elsewhere are controlled by (4). The complete inhomogeneous source outputs use the original spinor factors, source order and algebraic transposition throughout.

In particular for each Taylor degree \(n\) the coefficient tensor with any original link anchored is bounded by the corresponding rooted constant times \(r^{-n}\) in exponential connected-tree weights (tensor divided by \(n!\), equivalent to multisets). If ordered invariant differentiation uses separate ordered one-link exponentials, the same network/path majorant applies, scaling an \(n\)-mark group to \(|z_j|\le r/n\), so each fixed-order ordered derivative has uniform anchored bound and the original Lie-generator order; no commutation of generators on the same link is used. The Taylor coefficient statement on the common determinant chart is stronger than separate fixed-order existence.

## 5. Scope and exact replay

This addresses all literal C04 clauses conditioned on the reviewed C01–C03 and existing A04. It does not close those dependencies by assertion, give a joint gauge-integral estimate, tune a critical mass, or provide a uniform all-degree norm for an interacting non-Gaussian coarse gauge fiber. Standalone verify_overlap_C04.py directly compares every exterior coefficient of six exact quadratic fixtures with (1), including four singular unlifted matrices. It verifies exact kernel bijections and both source Schur blocks, 114 assertions. This small coefficient replay complements, rather than replaces, the actual 81-path/collar locality arguments here and in C01–C03.

Radius convention clarification: use the norm-one adjoint generator basis of the published marked_locality.md and C03's right multiplication R(e,z)=R(e,0) exp(Σ_a z_e,a T_a). The published 1/6144 entrywise complex-link radius works directly on this chart: right multiplication and inverse left multiplication by an original real orthogonal matrix each have norm one, and the same e^(1/2048)−1 bound applies without a coordinate rotation or Jacobian. Define K_2 using C02's radial Cauchy bound in exactly this right chart. Thus r_02=min(1/12288,c_*/(4K_2)) is literal for (6), with no unidentified rescaling. All constants may be taken uniformly on 0<=m<=1, or on any fixed bounded nonnegative interval; for individual larger m the same displayed r(m) applies without an unbounded-mass uniformity assertion.

One literal radial constant is K_2=12288[m+513|1−m|+2]. On the full 1/6144 chart the published marked-locality bound gives ||D(z)||<=513. Disjoint cells plus length<=8 products give both ||Q(z)|| and ||Q^sharp(z)||<=exp(8/2048) by Cauchy–Schwarz across each cell's 81 weights, so ||Q^sharp Q||<2. Restriction to the complex ray z=t z_unit, with ||z_unit||_∞=1, gives ||L(z)||<=m+513|1−m|+2 on radius 1/6144. A one-variable Cauchy estimate for its Taylor series, summed at half radius, gives ||L(z)-L(0)||<=K_2||z||_∞. This is volume independent and does not invoke smoothness of the real collar on that complex ray.

