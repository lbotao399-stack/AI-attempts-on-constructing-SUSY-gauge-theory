# Diffuse primitive AP overlap comparison in the true massless vacuum law

This is a quantitative source-relative reduction for the **signed** diagonal one-fermion reflection block after the untwisted A09 chirality split. It uses the actual capped massless adjoint-overlap Pfaffian gauge law, actual AP signs and physical source rows. It compares to a genuine free AP Wilson reflected kernel, with an exact quartic spatial-momentum error, but the actual gauge-frame correlation of the resulting Wilson comparator is explicitly retained. Neither the inverse spectral tail nor that marked gauge correlation is assumed positive or neglected. No full B02 or score claim.

## Literal same-label signed two-row form and the filtered kernel

Work on the isotropic \(N^4\) running torus with the original massless \(D=D_0\), \(\beta=4\log N\), and true normalized positive gauge law \(d\nu=Z_{\rm phys}^{-1}\operatorname{Pf}(CD)\,d\mu_g\) including the exact \(W_\beta\) plaquette factor. Choose bounded gauge-covariant positive-half row sources of the same donor-\(\Gamma\) chirality (the chirality sectors of the full one-fermion reflected Gram decouple exactly by untwisted A09). The primitive fermion time flip is the actual \(R=-\gamma_4C\); its action flips \(\Gamma\), so this block inserts opposite-\(\Gamma\) reflected and positive rows. Invertible-field covariance gives \(-R^T(CD)^{-1}=\gamma_4 D^{-T}\) with the actual two-row Berezin sign. The cross-half identity contact vanishes. At \(P=\operatorname{Pf}(CD)=0\), the opposite-primitive-chirality two-row coefficient vanishes by the proved actual cofactor domination, so the normalized form can be computed \(\nu\)-almost everywhere using the literal
\[
 K=D^{-1}-1,\quad K^\dagger K=S^{-1}-1,\quad S=D^\dagger D .
\]
There is no dropped zero-mode contribution in this particular channel.

For \(0<\varepsilon\le1\) set \(K_\varepsilon=(D^\dagger-D)[2(S+\varepsilon^2)]^{-1}\) on all fields. The spectral identity on invertible fields gives
\[
 K-K_\varepsilon=K\,\frac{\varepsilon^2}{S+\varepsilon^2}.
\]
For row norms \(\le M_v,M_w\) and deterministic support \(S_w^{\rm site}\) (including all spin/color there), the actual error of the ordered reflected bilinear with this replacement is bounded by
\[
 M_v M_w
 \sqrt{|S_w^{\rm site}|\,
 \tau_\varepsilon},\qquad
 \tau_\varepsilon=\frac1{N^4}
   \mathbb E_\nu\operatorname{tr}\!\left[
     \frac{\varepsilon^4(1-S)}{S(S+\varepsilon^2)^2}\right].
\]
One may take the smaller support by the symmetric bound. This is operator Schwarz on each field (the gauge-dependent row is still bounded and supported), probability Schwarz, and physical translation invariance for the positive trace. Moving the actual AP seam by a time translation is a real site sign conjugation with unit Berezin determinant. The trace is a **same-vacuum inverse-soft-window density**, not a difference of massive and massless ensemble susceptibilities. It is bounded by the same-vacuum trace density of \((1-S)/S-(1-S)/(S+\varepsilon^2)\); replacing the second integrand by a massive Pfaffian reweighting would change the statement. The right side may be large; no pressure estimate alone controls it.

## Local weak-curvature comparison with the actual normalized vacuum unchanged

Take the positive and reflected supports inside a simply connected two-half lattice box of linear size \(R\ll N\), in a lift with the original AP line retained. Use two half-local coordinate trees rooted at neighboring vertices joined by one actual reflection-cut temporal bridge. For spatially diffuse sources the within-slice trees used to dress the source profile can be chosen as the corresponding subtrees. Their joint straightening is an actual gauge transformation, identity outside a larger box after fixing arbitrary extensions, and preserves every raw ordered source coefficient and \(P\). Each weak-field link in the needed box is bounded, in this joint gauge, by \(C R^2\max_{\rm box}\|1-U_p\|\), by moving unit coordinate steps through unit squares in the contractible box and telescoping the corresponding unitaries. One can use lexicographic paths in each half with the bridge joining roots, so path lengths are \(O(R)\) and the number of used unit squares is at most \(C R^2\). Use the already-proved true massless bare-pressure control at this running coupling, giving \(\mathbb E_\nu\|1-U_p\|^2\le C\log(2+\beta)/\beta\) per plaquette (translation invariance and finitely many orientations suffice). Bounding the square of the maximum by the sum over \(O(R^4)\) plaquettes yields
\[
 (\mathbb E_\nu\sup_{\rm box}\|U^{\rm gf}_e-I\|^2)^{1/2}
 \le C R^4 \sqrt{\log(2+\beta)/\beta}.
\]
This comparison uses no Pfaffian quotient between actual and flat fields or weak-chart replacement for the vacuum law.

Approximate \(D\) by its bounded binomial sign polynomial \(D_\ell\) of range \(O(\ell)\), uniform operator error \(\le C q^\ell\), \(q<1\), using the actual Wilson-kernel gap on the hard collar (and the free gap). For any unitary link field, including the artificial patched one, \(\|D_\ell\|\le1\): the truncated scalar binomial approximant to the sign is bounded by 1 on the norm-controlled spectrum. Approximate the filtered inverse by the first \(L\) terms
\[
 K_{\varepsilon,L}(D_\ell)=\frac{D_\ell^\dagger-D_\ell}{2}
       \frac12\sum_{j=0}^{L-1}\left[1-\frac{D_\ell^\dagger D_\ell+\varepsilon^2}2\right]^j .
\]
Its range is \(O(\ell L)\); its tail versus exact \(K_\varepsilon(D_\ell)\) is at most \(C\varepsilon^{-2}e^{-cL\varepsilon^2}\). Resolvent comparison with \(D\) gives at most \(C\varepsilon^{-4}q^\ell\). The finite filter is Lipschitz in \(D_\ell\) with constant \(C\varepsilon^{-4}\), since its common Neumann factors have norm at most \(1-\varepsilon^2/2\), and summing their telescoping \(j\)-factors is \(O(\varepsilon^{-4})\). The sign polynomial is Lipschitz in the Hermitian Wilson kernel by the finite bounded-power telescoping estimate \(C(\ell+1)^2\).

Pad the box beyond the polynomial range and replace links outside it by identity **only to evaluate its range-limited matrix element** after the joint gauge straightening. This leaves the actual needed finite polynomial entry unchanged. It lets one compare the artificial Wilson kernel in global operator norm to the free AP kernel using only the displayed local link deviations. The patched field need not satisfy the collar; only bounded polynomial norm comparison is used for it. The actual normalized filtered two-row difference from the true source rows in the free AP filter (with their simultaneous straightened color frames) is therefore at most \(C M_vM_w d_\beta\), where
\[
 d_\beta=\varepsilon^{-4}q^\ell+
 \varepsilon^{-2}e^{-cL\varepsilon^2}+
 \varepsilon^{-4}(\ell+1)^2 R^4\sqrt{\log(2+\beta)/\beta}.
\]
Use \(\varepsilon=\beta^{-1/100}\), \(\ell=C_1\log\beta\), \(L=C_2\varepsilon^{-2}\log\beta\), and \(R\) a sufficiently padded constant times \(L\ell\) plus support radius of that order. Then \(d_\beta=O(\beta^{-0.38}(\log\beta)^{11})\) with appropriate fixed large \(C_1,C_2\). This is an actual physical normalized local comparison, not an assumed bound on the soft residual.

## Exact quartic spatial Wilson comparator, preserving free AP clocks

For the literal free symbol write \(s_\mu=\sin p_\mu\), \(W=\sum_\mu(1-\cos p_\mu)\), \(b=W-1\), \(r=\sqrt{b^2+|s|^2}\ge1\), \(W_{\rm sp}=\sum_{i=1}^3(1-\cos p_i)\). The \(\Gamma\)-odd free overlap propagator and twice the \(\Gamma\)-odd massless free Wilson propagator in these donor conventions are respectively
\[
 K_{\mathrm{ov},\rm free}(p)=-\frac{i\gamma\cdot s}{r+b},\qquad
 2K_{\mathrm{W},\rm odd}(p)=-\frac{2i\gamma\cdot s}{W^2+|s|^2}.
\]
The exact difference is
\[
 -\,i\gamma\cdot s\,
 \frac{(r-1)^2}{(r+b)(W^2+|s|^2)}
\]
since \(W^2+|s|^2=2(r+b)+(r-1)^2\). Also
\(r-1\le C W_{\rm sp}W\), \(r+b\ge W\) and \(W^2+|s|^2\ge2W\). Thus the difference factors as a bounded spin multiplier times \(W_{\rm sp}^2\), uniformly in **every actual AP temporal frequency**. In particular it is identically zero at \(p_{\rm sp}=0\), not just in a continuum scaling approximation. For the simultaneous tree-straightened rows \(v^{\rm gf},w^{\rm gf}\), the exact comparison error is bounded by \(C\|W_{\rm sp}v^{\rm gf}\|_2\|W_{\rm sp}w^{\rm gf}\|_2\). Smooth diffuse half profiles dressed by their within-slice subtrees have this derivative controlled by their spatial envelope; one must not deduce smoothness of arbitrary gauge-dependent rows solely from spatial support.

The free unfiltering tail has normalized trace density \(O(\varepsilon^2)\) uniformly on the isotropic AP torus of these cutoffs. Indeed the free singular values are bounded below by a positive multiple of \(|p|\) near zero and by a constant away, with no AP zero; the normalized count below \(u\) is \(O(u^4)\) above its first nonzero frequency. Dyadic summation of \(1/u^2\) below \(\varepsilon\) and \(\varepsilon^4/u^6\) above \(\varepsilon\) yields the stated bound (the same inequality holds when \(\varepsilon\) is smaller than the first frequency). Its local source cost is \(C M_vM_w\varepsilon\sqrt{|S_w^{\rm site}|}\). Thus the signed native diagonal reflection is compared to the true Wilson signed kernel with all error terms explicit, including the two genuinely unresolved physical quantities below.

## Signed gauge comparator is a marked bridge form, not a consequence of free RP

Let \(G^{\rm br}_{\mathrm W}\) denote the fixed free AP Wilson reflected bilinear, with factor 2 above, evaluated on the half-local tree-straightened rows and their **actual** connecting bridge \(\operatorname{Ad}g_\partial\), then averaged in \(d\nu\). Equivalently the free Wilson reflected kernel at zero gauge field in spin/time/space has a positive square root by its free transfer theorem; apply that fixed square root to the half-local row coefficients to obtain finitely many scalar color vectors \(\varphi_j(U_+)\) in the root frame. Then the gauge part of the comparison is a sum of actual
\[
 \mathbb E_\nu\big[(\Theta_{\rm gauge}\varphi_j)^T
                        \operatorname{Ad}(g_\partial)\varphi_j\big]
\]
with conjugation and bridge orientation chosen by the actual cut. This factorization is just contracting the color identity of the fixed free kernel after joining the half trees. It still requires a signed **marked gauge** statement in the actual Pfaffian vacuum measure. Free positivity does not imply it because at the same gauge configuration the left and right half-local color frames need not be paired, and the gauge-only RP of the pure Wilson/collar measure is not RP of \(\nu\). In particular no result is obtained by replacing the actual bridge with its diagonal expectation or treating the two color frames as independent.

For the real part of the physical same-label reflection Gram the rigorous lower comparison is therefore the signed comparator \(\operatorname{Re}G^{\rm br}_{\mathrm W}\) less the sum of
\[
 C M_vM_w\Big(d_\beta+\sqrt{|S_w^{\rm site}|\tau_\varepsilon}
                   +\varepsilon\sqrt{|S_w^{\rm site}|}\Big)
       + C\,\mathbb E_\nu\!\left[
          \|W_{\rm sp}v^{\rm gf}\|_2\,\|W_{\rm sp}w^{\rm gf}\|_2\right].
\]
All quantities are either exact actual normalized source or vacuum objects, or quantitative fixed free AP comparisons. Thus a nonnegative asymptotic lower bound for the actual marked adjoint bridge form and a source-scale inverse-window bound would close this particular diffuse one-field comparison.

There is a genuinely limited unconditional filtered statement: if a bounded Lipschitz **local** adjoint marker is left unrescaled (e.g. local loop vector followed by a spatial diffuse profile of \(\ell^2\) norm one), its value at an exactly flat contractible patch is zero by the SU(2) stabilizer. The actual local-pressure and tree estimate then give \(\mathbb E_\nu\|\mathrm{marker}\|^2=O(\log(2+\beta)/\beta)\) for fixed marker support. Since \(\|K_\varepsilon\|\le1/(2\varepsilon)\), the **filtered** one-field reflected amplitude of these markers vanishes absolutely as \(\beta\to\infty\) with the chosen \(\varepsilon\). This bound also kills the comparison signal; it is not a nontrivial lower bound for a renormalized physical marker, and it does not remove \(\tau_\varepsilon\) from the unfiltered source.

The exact replay checks 3,240 denominator and finite Neumann identities over rationals, not a physical marked-bridge sign or soft spectral tail. No score claim.
