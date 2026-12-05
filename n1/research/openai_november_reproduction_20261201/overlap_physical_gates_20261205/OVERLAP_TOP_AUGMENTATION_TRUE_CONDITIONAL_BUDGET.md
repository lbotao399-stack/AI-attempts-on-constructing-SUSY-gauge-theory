# Vanishing actual top augmentation on certified flat repair fibers

Use rg's exact augmentation \(P=Q_b^\ast Q_b\) and \(P^+=P+R\), rank \(R\le8\), from the literal \(u,v,\Gamma,J\) orbit on the same field. With \(A=D+\tau P\), \(\tau=(bc_b)^{-1}=2/(b-1)\), the original top is \(c_b^{r/2}\mathrm{Pf}(CA)\), and the stripped version is \(S_P=(1+\tau)^{-r/2}\mathrm{Pf}(CA)\); define \(S_{P^+}\) analogously with the actual enlarged rank. Thus \(F^+/F=S_{P^+}/S_P\) is the desired normalized diagnostic. No \(p(D)\) or signed denominator substitutes for the original top. The certified class is a fixed original exterior/optional fixed coarse Haar product fiber compatible with a trivial flat AP gauge reference \(U_0\), and k varied independent fine links. No ambient coverage is claimed.

The original overlap gauge law uses \(e^{(\beta/2)\mathrm{Tr}U_p}w(U_p)\), not just gauge-Wilson. The admitted closure has fundamental plaquette cap \(1/120\) and the pinned donor \(H^2\ge I/2\) globally. No actual Wilson sign crossing is present on this support. Group Cauchy–Schwarz gives \(w(U)\le w(1)\), and smoothness plus inversion symmetry give \(w(U)/w(1)\ge e^{-C\|1-U\|^2}\) near identity. Untouched plaquettes cancel on a fixed exterior. Candidate points outside admitted support carry zero physical weight.

## Actual flat top reference, without inverse loss for local variations

Set \(A_0=D_f+\tau P_0\), \(P_0=Q_f^\ast Q_f\). The positive-width high-shell gap gives \(\|A_0^{-1}\|\le Cb\). More precisely,
\[
 A_0^{-1}=(I-X Q_f)D_f^{-1},\quad
 X=D_f^{-1}Q_f^\ast(\tau^{-1}+Q_f D_f^{-1}Q_f^\ast)^{-1},\quad
 \|X\|\le C .
\]
To prove the last bound, in each flat coarse Bloch fiber of momentum k use the squared sinc alias weights summing to one. The central alias has a uniformly positive weight for small \(|k|\); its inverse and imaginary Clifford vector have scale \(b/|k|\), while all noncentral aliases are \(O(b)\) since their fine distance from zero is at least \(c/b\). Hence for a fixed sufficiently small \(|k|\) the compressed imaginary norm is at least \(c b/|k|\), while the numerator is \(O(b/|k|)\); the inverse middle has norm \(O(|k|/b)\) by the same Clifford structure. Away from small k every inverse multiplier is \(O(b)\) and the inverse middle is at most \(\tau=O(1/b)\) by accretivity. AP excludes exact free zero. Also \(A_0^{-1}Q_f^\ast=\tau^{-1}X\).

On the true AP fine grid the inverse reference local endpoint columns \(D_f^{-1}B(z-H_f)^{-1}E_e^\ast\) have uniform \(\ell^2\) norm for any fixed internal spin map B on the uniform sign contours, by \(V^{-1}\sum_p |p|^{-2}\le C\). The common admitted Wilson gaps, contour resolvent difference, and finite-rank physical link perturbation decomposition therefore give
\[
 \|A_0^{-1}(D-D_f)\|_1\le C\sum_e\operatorname{dist}(U_e,U_{0,e}).
\]
The exact expanded root paths are coordinate-monotone: each successive level maps a site root to a coordinatewise lower ancestor inside its cube, expanding a coarse positive link to a straight fine path. A given microscopic edit occurs at most once per root path. Then on a touched terminal block, \(\|Q-Q_f\|\le C\sum_{e\in B}\operatorname{dist}(U_e,U_{0,e})\) by normalized product telescoping, and \(P-P_0\) has rank at most 24 per touched block. Hence the positive-width projection cost
\[
 \tau\|A_0^{-1}(P-P_0)\|_1\le C\sum_e\operatorname{dist}(U_e,U_{0,e}),
\]
with no additional b factor. In particular the true relative trace \(\|A_0^{-1}(A-A_0)\|_1\le Ck\) for all admitted candidates and \(Ck\delta\) on a small fixed-link cap.

On a fixed coarse gauge product fiber, solve one microscopic link per affected straight product exactly as UV20 (or at the chosen intermediate level if those products are fixed). Haar is the normalized product in the independent links. An independent variation of radii \(\delta_e\) forces the solved link to move by at most \(C\sum_{\rm chain}\delta_e\); the total over edited and solved links is bounded by \(C\sum_e\delta_e\). If needed take \(\delta_e\le\delta/n_{\rm chain}\), where \(n_{\rm chain}\) is the number of active independent links sharing that constraint; this explicitly pays the chain cap factor but no b penalty at fixed k. A flat repair is required to be compatible with the actual exterior and product constraints, not selected in an independent Haar history.

## Actual sharp-time source orbit and vanishing conditional augmentation

Assume u and v are supported on a union of at most L microscopic time slices with arbitrary spatial/color/spin profiles; onsite \(\Gamma,J\) preserve that same time support. Write W for the span of their exact candidate orbit. For all \(w\in W\),
\[
 \|Q w\|\le\sqrt{L/b}\|w\|,\qquad
 \|D_f^{-1}w\|\le C\sqrt{LN}\|w\|.
\]
The first bound holds for the *actual* candidate transported Q by Cauchy–Schwarz on the occupied fraction of each block (unitary transports). The second follows by spatial Fourier and the time-source bound \(\|\widehat w(q,p_4)\|^2\le(L/N)\sum_{t\in\mathrm{supp}}\|\widehat w(q,t)\|^2\), then \(\|D_f^{-1}(q,p_4)\|^2\le C|p_4|^{-2}\) and the genuine AP mesh sum. Consequently \((I-P)\) is uniformly conditioned on the whole W if \(b\ge2L\); no linearly dependent orbit rows need to be divided individually. The flat A0 inverse identity and \(\|A_0^{-1}P w\|\le Cb\sqrt{L/b}\|w\|\) now give
\[
 \eta:=\tau\|A_0^{-1}R\|_1\le C\,\mathrm{rank}(R)\sqrt{L/b}
\]
when \(N/b\) is bounded. This is the exact actual candidate field-dependent R, including rank changes.

For each actual candidate form the polynomial \(g(t)=\mathrm{Pf}(C(A+t\tau R))/\mathrm{Pf}(CA_0)\) in complex t. Its square is the relative determinant, hence \(|g(t)|\le\exp[(Ck+\eta|t|)/2]\) by the relative trace norm. Cauchy on disks of radius comparable to \(1/\eta\) yields
\[
 |\mathrm{Pf}(C(A+\tau R))-\mathrm{Pf}(CA)|
 \le C e^{Ck}\eta\,\mathrm{Pf}(CA_0)
\]
for \(\eta\le1/4\). This is linear in η and remains valid through a singular candidate pivot; no inverse Pf is used. The exact deterministic rank normalization \((1+\tau)^{-\mathrm{rank}(R)/2}\le1\) and rg's stripped monotonicity give the same positive upper for \(S_{P^+}-S_P\) relative to normalized reference.

In the real compatible reference cap, take \(\delta=c/\sqrt{\beta+1}\) for fixed k at large β, or \(\delta=\min(c/\sqrt{\beta+1},c'/k)\) more generally, and adjust by the chain multiplicities above. Then \(\|A_0^{-1}(A-A_0)\|_1\le1/2\) and the original cap top body is at least \(e^{-Ck\delta}\) times the reference. Each affected plaquette is \(O(\delta)\) from identity, so the full Wilson-plus-w factor costs \(e^{-Ck(1+\beta)\delta^2}\). Every candidate weight is at most the reference local weight. Thus, in exact original T_b units,
\[
 B_{\mathcal F}:=
 \frac{\int_{\mathcal F}W(S_{P^+}-S_P)}
      {\int_{\mathcal F}W S_P}
 \le C_k(\beta+1)^{3k/2}e^{Ck}\sqrt{L/b}
 \longrightarrow 0
\]
for fixed k,L, \(b\asymp N\), and original \(\beta=4\log N\). For growing k retain the explicitly declared chain/trace cap entropy. The condition is literal sharp-time support, not smoothing of a broader temporal observable. The proof is termwise for the actual source sum with its native coefficients. There is no assertion about coverage of these exteriors, unrepresented complement, or the signed Ward determinant.

On admitted support all Wilson H spectra are uniformly gapped, so a fixed relative determinant negative moment costs at most \(e^{C_q k}\) by finite-rank matrices and the exact reference gap; the previous edgewise tensor-Haar fractional lemma can additionally be used on the whole reference Haar fiber as a diagnostic, with the same stated conditional top conversion. Neither approach introduces a near-Wilson-zero event into the actual supported regulator.


## Cancel the fixed-k cap entropy with the actual constrained gauge fiber

The previous \(C_k\beta^{3k/2}\) can be removed for fixed k in the genuinely flat-reference exterior, including standard disjoint terminal straight product constraints with flat targets identity. The proof works at fixed k and makes no claim of a uniform quantitative constant as k grows.

In the flat-reference gauge, all truly frozen fine links are identity. Form graph components by adjoining those frozen edges and, for every constrained straight product, a virtual edge joining its two endpoints (the fixed target is the identity). Gauge transformations constant on these components preserve all frozen microscopic links and the specified product values. Each dependent/solved link has its endpoints connected by the rest of its own chain and the virtual edge; thus the quotient graph is connected using just the independent varied links. Gauge-fix a spanning tree of these independent edges in the quotient; the ordinary product Haar Jacobian is exactly one, and the normalized orbit factor is one for gauge-invariant integrands. The literal source orbits transform covariantly, so the original and augmented top densities are gauge invariant here. Let \(k'\le k\) be the remaining independent fine link count. The same construction without virtual edges covers ordinary fixed microscopic exteriors.

For fixed k and N large there is an untouched winding representative in each lattice direction, because only \(O(k)\) fine links (including solved links) vary and there are order \(N^3\) straight representative lines. Every exactly flat candidate on this conditional manifold therefore has trivial fundamental periods and is a pure gauge field. Its pure gauge group values are constant on frozen components and along the virtual constraints, so after quotient tree fixing the only flat configuration is the identity. At the identity the Hessian of the Wilson deficit is positive definite in all \(3k'\) remaining chart coordinates. If its quadratic form vanishes, the infinitesimal fine link variation is curl-free and has zero winding periods; it is a discrete gradient. The solved link derivatives enforce the linear sum around its product, so its gradient is constant on both frozen and virtual connections. Its zero quotient-tree variation forces the gradient to vanish. This argument concerns the exact constrained first-order chart, not independent fake variations of the solved links.

For fixed k the affected plaquette density on these variables is a function of a finite number of words of bounded length \(O(k)\) in the independent variables and their inverses (all unchanged factors are identity); there are finitely many word-incidence types. The unique flat zero and its positive Hessian therefore give a uniform, possibly poor constant \(C_k\) in the ordinary conditional pure-gauge Gaussian upper
\[
  \int_{\mathcal F} W \le C_k\, W(U_0)\,(\beta+1)^{-3k'/2}.
\]
Here the compact complement away from the identity has a strictly positive minimum deficit, and \(w\le w(1)\) everywhere; the overall fixed exterior plaquette factor cancels. For the matching projected top reference lower, the same quotient variables in a \(c_k/\sqrt{\beta+1}\)-cap obey the exact relative trace estimate and the true local w/Wilson lower from above, so
\[
 \int_{\mathcal F} W\,S_P
 \ge c_k\,W(U_0)S_P(U_0)(\beta+1)^{-3k'/2}.
\]
Combining with the already pointwise raw difference shows \(B_\mathcal F\le C_k\sqrt{L/b}\) in the **actual** top normalization, uniformly \(\beta\) in the intended regime. This improvement does not presume that the original conditional positive measure can be replaced by a Gaussian gauge law; the Gaussian estimates are bounding upper/lower integrals with matching dimension after exact quotient gauge fixing. It applies to a flat-compatible original endpoint product fiber, not an ambient construction of such fibers and not a bound on their complement.


## Open exterior class (fixed fine links, no nonflat coarse product constraints)

One can enlarge the exactly flat exterior to a genuine open set for the original fixed-fine-exterior conditional law. Fix k and suppose an exterior-compatible full reference has \(\max_e\|U_{\mathrm{ref},e}-I\|\le c/b\) in a gauge. For example one can set the free reference links to identity in that gauge. The globally near-flat reference obeys \(\|A_f^{-1}(A_{\rm ref}-A_f)\|\le Cb(c/b)<1/2\), by the original contour and rooted transport estimate. This preserves the uniform endpoint inverse columns and the sharp-time \(C\sqrt b\) bound of the flat reference through the left inverse perturbation. Reference Wilson resolvents also preserve the local left column bounds: insert \(R_{\rm ref}(z)-R_f(z)=R_f(z)(H_{\rm ref}-H_f)R_{\rm ref}(z)\); the only use of the bulk \(A_f^{-1}\) costs \(b\cdot(c/b)=O(1)\). Thus the candidate-reference relative trace comparison and the same linear augmentation bound hold with \(A_{\rm ref}\) rather than \(A_f\).

It remains to cancel the conditional gauge entropy. Use the pure flat-frozen graph auxiliary to parameterize the independent varied links: it is an exact Haar quotient tree plus one gauge parameter per non-giant frozen component. Only the auxiliary frozen edges are replaced by identity in constructing this parameterization; *physical configurations and integrands are not replaced*. For each candidate independent variable set, the original local Wilson deficit is at least half the auxiliary flat-frozen deficit minus \(C k/b^2\), by the triangle inequality for plaquette distances and the size of the unchanged frozen link deviations. Thus the original gauge upper has the same \((\beta+1)^{-3k'/2}\) decay up to \(e^{C\beta k/b^2}\). The smooth w bound above is retained.

For the lower integral use all flat-tree gauge parameters and a quotient-coordinate cap of radius \(c_k/\sqrt{\beta+1}\). When evaluating the actual integrand, gauge transform the whole field by these parameters to put its varied links in the displayed small tree coordinates; its frozen links on each old component are only conjugated by the component's constant gauge. Fix the giant component parameter to identity. Every other component has \(O_k(1)\) sites: the edge boundary is at most k and the torus isoperimetric bound for sets of size at most half volume gives \(|\partial S|\ge c|S|^{3/4}\). For completeness, project onto three coordinates in each direction, use Loomis–Whitney to find a projected count at least \(|S|^{3/4}\), and subtract the completely occupied lines, at most \(|S|/N\le2^{-1/4}|S|^{3/4}\); every partially occupied periodic line contributes at least two boundary edges. With k fixed there is a unique giant component for large N, and only \(O_k(1)\) frozen internal links are modified by the nontrivial parameters. Their variation is \(O(c/b)\), the free edits differ from reference by \(O(c/b+\beta^{-1/2})\), and the exact original local projector/Wilson trace comparison gives a uniform relative Pf lower. Actual source gauge covariance and all plaquette factors are preserved by this transformation. The candidate configurations of this lower cap remain in the true w-support because their plaquettes are small after the gauge transformation. This proves the same exact normalized \(B_\mathcal F\le C_k\sqrt{L/b}\) for this open class of ordinary fixed exteriors at \(b\asymp N,\beta=4\log N\). The argument does **not** yet cover general nonflat fixed terminal product values, for which solved-link chain rotations need another estimate.

The class has genuine strictly positive normalization under the original top law for each finite cutoff: it contains the spanning-tree coordinate cap \(\delta\lesssim b^{-1}\), with the actual Pf lower comparable exponentially in volume to the free positive top body. Comparing to the crude true gauge/top upper lower bounds its normalized probability by at least \(\exp[-C V(1+\log b)]\), with the common maximal Wilson and \(w(1)\) factors canceled. This guarantees nonzero open coverage, not a useful ambient fraction; most-cell weak geometry at \(\beta=4\log N\) does not imply this global \(1/b\) reference cap.
