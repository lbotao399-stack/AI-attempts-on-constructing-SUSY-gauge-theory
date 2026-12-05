# Blind extended AP sector: exact Pf/cofactor audit and surviving visible B08.5 comparison

2026-12-05. Same actual retained χ and literal fine s, true \(W\,\mathrm{Pf}(C A)\), \(A=D+\tau Q^\ast Q\), \(\tau\asymp a,\ B=b^{-1/2}Q\), \(b\asymp N\). No deletion of original terminal/physical rows, Pf, or Gaussian contacts. Starts from the blind root-tag obstruction, not from a top inverse cubic assumption. No ambient occupation statement.

## 1. Exact pole split preserves the same Wilsonian log, even through zero

Fix a charge-compatible low/high projection (also chirality-compatible when using ordinary A blocks). In the skew frame put
\[
 \mathcal A=C A=\begin{pmatrix}M_l&T\\-T^T&M_h\end{pmatrix},\qquad
 S=M_l+T M_h^{-1}T^T.
\]
Only require high block invertible. With the native fine plus source and physical retained width, set \(j=s-c_b^{-1}B^\ast\chi\), \(r=Cj\), including all literal source-dependent coefficients and the inherited spin/color orientation. The actual source exponent is the deterministic \(\frac12 c_b^{-1}\chi^TC\chi\) plus \(\frac12 r^T\mathcal A^{-1}r\). In exact fixed-field splitting it is \(h+\ell\), where \(h\) uses only \(M_h^{-1}\) and the retained deterministic term, whereas \(\ell=\frac12\widetilde r^T S^{-1}\widetilde r,\ \widetilde r=r_l-T M_h^{-1}r_h\). The true top is exactly \(p_H p_S=\mathrm{Pf}(M_h)\mathrm{Pf}(S)\) with the same common orientation. In particular, comparing Wilsonian logs with or without explicit low insertions while holding the actual measure fixed yields the exact coefficient difference
\[
 [\chi^2s^2]\Big(\mathrm{Cov}_{W p_A}(h,\ell)
 +\tfrac12(\mathbb E_{W p_A}\ell^2-(\mathbb E_{W p_A}\ell)^2)\Big),
\]
where every term is evaluated by the original normalized numerator integral. At singular fields use polynomial cofactor extension before dividing by the global normalizer, not an assertion that the raw insertion is absolutely continuous with respect to \(p_S\). The mixed connected signs are those of the actual ordered Grassmann expansion, unchanged by writing this comparison.

**Audit moments.** Write \(m=\frac12\dim S\) and increasing skew singular pairs \(\sigma_1\le\cdots\le\sigma_m\). Multiplication by \(p_S\) makes each pole insertion polynomial. A coefficient with two exact attached effective rows \(z_i,z_j\) is bounded by
\[
 C_m\|z_i\wedge z_j\|\prod_{k=2}^{m}\sigma_k ,
\]
and a four-row coefficient of \(p_S\ell^2/2\) is bounded by
\[
 C_m\|z_1\wedge z_2\wedge z_3\wedge z_4\|\prod_{k=3}^{m}\sigma_k .
\]
This is the unitary skew canonical form followed by wedge Cauchy (or complementary Pfaffian expansion). Multiply these envelopes by the true \(W|p_H|\) and divide by the original top partition; terms including \(h\) keep its exact factor/oscillation. Disconnected products of one-insertion moments in the logarithm stay separate. For \(m=1\), the four-row term is identically **zero**, even at the singular point; nevertheless the disconnected product of averaged two-row terms need not vanish. In particular bounding \(\ell_{\chi\chi}\ell_{ss}\) and \((\ell_{\chi s})^2/2\) separately by an inverse-square moment can be false or unnecessarily divergent. Their sum is the actual four-row polynomial, not two independent poles. This audit is valid with no bare norm assumption about the curvature rows.

In ordinary A blocks the exact attached retained leg is \(b^{-1/2}(Q_l-Q_h H^{-1}A_{hl})\), and its other side is related by the actual Γ/charge intertwining. The fine leg \(s\) is \(P_l s-A_{lh}H^{-1}P_hs\) (unitary C conversion as above). Hence it is **effective** low blindness, not just a vacuum near-zero mode or \(Q_l\) alone, that must be checked.

## 2. Blind tagged exterior supports many release blocks without losing the low split

Take the earlier AP Cartan toron with two Cartan phase tags per terminal cell, \(K=\mathrm{polylog}(b)\) links per tag. \(L_0\) is its fixed eight-dimensional untagged charged low plane-wave subspace, \(Q_l=O(aK)\) from the exact hierarchy. The true top high block anchored on the tagged exterior satisfies cubic pointwise inverse bounds. A convenient proof refining the previous sparse Woodbury uses **single link** exponential localization factors along each thin tag: write the overlap defect as a sum of locally factored updates of size \(O(1/K)\) by simultaneous interpolation. The cubic weight of the actual free toron high reduced inverse has a uniformly bounded row sum restricted to the fixed number of thin one-dimensional tag lines, from the longitudinal \(\sum(1+r)^{-3}\) and exponential transverse tails. A 3G bound through those lines thus preserves cubic sitewise decay everywhere for the compressed high D inverse; projection off \(L_0\) does not change the free high inverse factors in this update. The genuine high contact \(+\tau Q_h^\ast Q_h\) then adds only \(O(b^{-3})\) to the kernel by exact accretive Woodbury and actual row weights \(b^{-2}\). This controls the tagged high anchor, not the full top inverse (which is still blind).

Release additional off-tree L-boxes, L fixed, at R spacing far from tag lines and one another, with cap θ and \(\theta(L+L^4b/R^4)\ll1\). Assume fixed physical fermion gap only on the **Wilson donor**, which holds here from the sup-link perturbation, including all releases. The number of boxes times \(L^4 a^4\) is \(f\asymp(L/R)^4\). Exponential local factors \(X_i\) on boxes satisfy \(\|X_i P_l\|\lesssim a^2 L^2\) because \(L_0\) consists of actual orthonormal plane waves, and \(\sum_i\|X_i P_l\|^2\lesssim f\). By the earlier physical high 3G argument, the **high inverse** H⁻¹ retains cubic weighted op/HS compression on boxes and true retained attachment \(\|Q_hH^{-1}X_i\|\lesssim a L^2\); this argument applies in the fixed projected high subspace, since the endpoint high inverse factors absorb the projections. Also \(\|H^{-1}\|\lesssim a^{-1}\), by anchored high sparse and contact comparison plus the column bounds. More explicitly, the unweighted \(\|H_*^{-1}X^\ast\|\lesssim L+L^2 b/R^2\) for the direct-sum X over release boxes follows by convolving two cubic full site kernels to \(C((1+d)^{-2}+b^{-2})\) in four dimensions and taking the block row sum. The perturbed bound differs by the bounded 3G Neumann factor. Thus the global norm cannot be silently multiplied by the number of releases.

Let
\[
 \alpha=C(aK+\theta f/a),\qquad 
 \delta\gg a^2 K^2+\theta f/a,\qquad
 f\asymp a\beta^{-\kappa},\quad\theta\asymp\beta^{-1/2}
\]
in the explicit scaling example below. These yield uniform, simultaneous estimates on the true cap:
- Low-low shift from releases is O(θ f). Released low-high/high-low factors have size O(θ√f) globally but must be contracted through the high local inverse before estimating the low Schur. Its release-release term is \(O(\theta^2 f S_{\rm row})\), \(S_{\rm row}=O(L+L^4 b/R^4)\). The original tag cross correction is O(a³K²), and the mixed tag/release term at most \(C a\theta K\sqrt f\) by the global high inverse. These are all \(o(a\delta)\) in the example. Hence true S has all \(\sigma_k\asymp a\delta\); its shifts over the real conditional cap are \(O(a\alpha)\).
- The exact effective retained leg's \(Q\)-part is O(α). For its released increment sum actual \(\|Q_hH^{-1}X_i\|\,\theta\|X_iP_l\|\), giving \(\theta f/a\). Original tag terms cost O(aK).
- The effective fine legs are not replaced by plane waves. On one literal support box i, \(\|F_R 1_{E_i}\|\lesssim a^2L^2\), similarly on the left: the release correction is bounded by \(C\theta a^2L^2\sum_j g_{ji}\) using actual high 3G; the original tag correction is bounded by the analogous thin-line weighted row sum from the sparse physical perturbation, and the original contact correction by \(\tau O(aK) O(aL^2)\). Here \(F_R=P_l-A_{lh}H^{-1}P_h\); all actual spin/source shapes are retained.
- The high retained \(L_h\) drift over all releases is O(\(\theta f/a\)) by integrating its local derivatives \(C\theta \|BH^{-1}X_i\|^2\). It is this **centered** high retained drift, not smallness of the local-pole fine contact, that matters below.

A concrete choice is \(\delta=\beta^{-(\kappa+1/4)}\), with \(R^4\asymp b\beta^\kappa\); then \(\alpha/\delta=O(\beta^{-1/4})\) and \(\theta S_{\rm row}\ll1\). All assumptions on the actual low Schur shifts hold. Full scalar sampled top inverse is still large: the two effective low legs on the sampled union differ by at most \(O(aK)+C\theta S_{\rm row}\sqrt f=o(\sqrt f)\) from the charged flat low legs there, by weighted high compression rather than the global leg bound. Thus the low routed \(f/(a\delta)\) term survives subtraction of the O(\(S_{\rm row}\)) high block; it diverges as \(\beta^{1/4}\). This is the same-grid blind obstruction even **throughout** the many-release thermal cap at this detune, not a no-pole reference.

## 3. Quantitative visible contact comparison at native local units

Let s_i,s_j be actual separated source pieces (distance ≳b), \(\bar q_i=\sup\|s_i\|,\bar q_j=\sup\|s_j\|\) in their literal normalization. Define natural *upper* bridge scale \(\mathcal B_{ij}=a^3 L^4\bar q_i\bar q_j\). It is not used as a fictitious Ward denominator. On the controlled chart, the true one-pole mixed χs response relative to its ordinary high scale \(a^{3/2}L^2\bar q_i\) has upper factor \(C\alpha/\delta\); χχ pole absolute unit is \(C\alpha^2/\delta\), ss pole relative to \(\mathcal B_{ij}\) costs \(C/\delta\). The last is allowed: its covariance with the high retained L uses actual centered drift O(α), not a loss from treating two raw moments independently. The exact double-pole coefficient, or the nonzero-S estimate followed by its Pf-cofactor polynomial extension, costs \((\alpha/\delta)^2\mathcal B_{ij}\). The mixed cross with one high and one low term costs \((\alpha/\delta)\mathcal B_{ij}\); disconnected products obey the same envelopes and are retained. Thus replacing only the explicit pole insertions by their exact accounting in the audit of Section 1 ensures visible low contribution \(O((\alpha/\delta+(\alpha/\delta)^2)\mathcal B_{ij})\), despite the divergent unweighted block inverse.

For high-only covariances the **original full Pf** can be handled rather than assumed to factor. In the controlled chart \(p_S(U)/p_S(U_*)=1+O(\alpha/\delta)\) relative, by its finite-dimensional exact low Schur throughout the real cap; high Pf orientation is fixed from the invertible anchored cap. The genuine full top law therefore differs in normalized density by \(O(\alpha/\delta)\) from the auxiliary high-Pf-only law, so high-only coefficient errors from this comparison are \(O((\alpha/\delta)\mathcal B_{ij})\). This is a bound on the difference, never replacing the actual physical measure in the result. The high-Pf law by itself meets the prior exact mixed log-Pf Dobrushin condition via its true high 3G and localized projected derivatives. The high-high connected coefficient on the full top law is thus bounded by its high covariance error plus this same density-ratio error. In total, the actual B08.5 two-local-piece connected coefficient, including all χ²ss terms and centered products, satisfies
\[
 \big|[\chi^2s_i s_j]\log \rho_{\rm Wilsonian}\big|
 \le C\left[\theta L^4 b^{-3}+\frac{\alpha}{\delta}
                  +\left(\frac{\alpha}{\delta}\right)^2\right]\mathcal B_{ij}.
\]
No bare \(\sqrt a\) assumption on s_i, and no scalar inverse bound for the true blind sector. This is a genuine source-weighted, same-history visibility comparison in a large conditional blind family. If summed over the literal source support, its actual source weights and native Ward/current denominator must be checked; the result does not claim an original ambient comparator lower bound, nor assert these tagged exteriors are typical. Exact factor \(\mathcal B_{ij}\) is an absolute error scale only.
