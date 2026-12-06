# C07: angular same-shell control of the native Wilson reflection deficit

Fix a genuine exterior and the actual one-link Haar reference. For nonzero staple write \(q=s u+r\xi\), \(u=s_e/|s_e|\), \(r=\sqrt{1-s^2}\), \(\xi\in S^2\subset u^\perp\). For zero staple select any fixed axis for this argument (the corresponding axis reflection preserves constant Wilson weight; it need not be gauge-covariant in that degenerate exterior). Haar disintegrates as \(c r\,ds\,d\omega(\xi)\) with normalized spherical area \(d\omega\). Write \(a=wb\) for the original conditional top density, \(w=c_e e^{\beta |s_e|s}\) the unchanged Wilson factor, \(Y\) the unchanged literal mark (zero by convention when \(a=0\)), and \(n=aY\), \(f=bY\). The actual collar, top Pfaffian or geometric proposal, and exterior normalizer are included in \(b\). Let \(I\) be a set of radii, so \(S:(s,\xi)\mapsto(s,-\xi)\) acts on the entire permitted algebraic sphere at a chosen radius; zero extension covers all actual collar exits. All integrals below run over \(I\), with genuine Haar and original densities.

The previous exact formula is \(H-F=\tfrac12\int|n+n_S| + L\), where \(H=\int |n|\), \(F\) is the accepted true two-stage flip rate before dividing by \(H\), and \(L\) is paired-top mismatch on opposite supported signs, zero elsewhere. Put \(E=\int a|Y|^2\) and let \(B=\int w(\sqrt b-\sqrt{b_S})^2\) be the ordinary antipodal squared Hellinger difference of the true top. Then
\[
 0\le L\le \min\Big\{2\sqrt{2 E B},\;\inf_{T\ge0}
   \big[T\int w|b-b_S|+2\int a|Y|\,1_{|Y|>T}\big]\Big\}.
\]
No derivative or inverse of the signed mark, and no inverse of \(b\), appears in these bounds. Indeed on the pair-supported set let \(a_*\) be the smaller top, \(a^*\) the larger and \(Y_*\) the mark at the smaller side. The old pointwise loss bound gives \(L(q)\le a_*|Y_*|(1-a_*/a^*)\) (since the common minimum signed density is at most \(a_*|Y_*|\)). The elementary inequality \(\sqrt{a_*}(1-a_*/a^*)\le2|\sqrt a-\sqrt{a_S}|\) and Cauchy–Schwarz give the first bound, using \(\int a_*|Y_*|^2\le2E\). On the truncation pair \(|Y|,|Y_S|\le T\), the old loss is at most \(T|a-a_S|\); on the complementary pair the minimum raw amplitude is at most the raw amplitude on whichever side exceeds T. Invariance accounts for the two identical tails. This also proves the bounds for true densities with nodes and zero extensions.

The quantities on the right can be supplied by **transverse same-shell** derivatives, not derivatives of the increasingly stiff Wilson action:
\[
 B=4\int w\,\big\|P_{\rm odd}(\sqrt b)\big\|_{L^2_\omega}^2\,c r\,ds
   \le 2\int w\,|\nabla_\omega\sqrt b|^2\,dq,
 \qquad
 \int w|b-b_S|\,dq\le 2\int w\,|\nabla_\omega b|\,dq .
\]
The first uses the first odd eigenvalue 2 of the unit \(S^2\), applied to the zero-extended \(\sqrt b\in H^1_\omega\) if that supplier is used. For the second, assume the corresponding zero-extended \(W^{1,1}_\omega\) regularity. A uniform unit tangent (in each tangent circle) gives a rotationally invariant unit-speed great circle from \(\xi\) to \(-\xi\) in time \(\pi\). Its position and unit tangent law are invariant along the path (a rotation of the orthonormal pair), and the average of the absolute projection of the tangent onto an actual gradient is \(2/\pi\) times that gradient norm. Integrating the fundamental theorem along the geodesic proves the bound first for smooth functions, then by Sobolev approximation. These true angular gradient integrals include collar variations; no unearned regularity at its edge is asserted. A geometric angular derivative of an actual ambient link function is \(r\) times the tangent component of the true unit \(\mathbb S^3\)-link derivative, so its squared coefficient is \(r^2\). Neither identity differentiates \(w\) and no typical-radius assertion is needed.

The signed-even term itself has a clean separation from the odd anchor. For each actual shell let \(\bar f=\int f\,d\omega\), \(P_{\rm ev}f=(f+f_S)/2\), and \(d(s)=\int \xi f\,d\omega\). Then
\[
 \tfrac12\int |n+n_S|=\int w\|P_{\rm ev} f\|_{L^1_\omega} c r\,ds,\qquad
 H\ge \int w|d(s)| c r\,ds.
\]
If the zero-extended signed angular density has an \(L^2\) Laplacian, then
\[
 \|P_{\rm ev}f\|_1\le |\bar f|+\tfrac16\|P_{\rm ev}\Delta_\omega f\|_2
\]
by the first nonconstant even eigenvalue 6 (degree two). Consequently the exact exterior-averaged lower bound uses the original Wilson-weighted dipole, true signed spherical means and higher even shell defects, and one of the two top mismatch bounds. It is an actionable native criterion with source contacts carried intact. Neither a physical dipole lower bound nor the needed actual angular top and signed-even pressures has been proved; this result does not certify cofinal flux, physical orientation or any score change. Numerical replay uses integer endpoints and exact spherical polynomial contractions; it tests the stated local identities, not the interacting ensemble.
