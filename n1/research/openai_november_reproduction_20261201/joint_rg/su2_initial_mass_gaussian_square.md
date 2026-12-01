# Actual initial conditional mass: a positive large-beta Gaussian coefficient

Use the literal first #157 outer gauge block and collapsed normalized fermion contact at fixed \(L,J,\lambda\). All statements concern the conditional retained coefficient at \(V=1\) in the original tagged/Pf-weighted law, not B08's signed Ward mass and not a later generated endpoint. Write \(B=L^{-1/2}Q_L\), \(c=(1-1/L)/2\).
For retained \(\chi\), put \(\psi=(D+B^*c^{-1}B)^{-1}B^*c^{-1}\chi\), and \(D'\chi=c^{-1}(\chi-B\psi)\). Taking the scalar product, using \(D\psi=B^*D'\chi\), gives at bare \(m=0\)
\[
 \Re\langle\chi,D'\chi\rangle
 = \tfrac12\sum_{\ell}\|\nabla_{U,\ell}\psi\|^2+
                  c^{-1}\|\chi-B\psi\|^2 .
\]
For the periodic external constant vector at flat \(U=1\), \(B\psi_0=\chi\), \(\psi_0=L^{-3/2}\chi\), and both squares vanish. (This periodic symbol is used only as a comparison coefficient for the AP test below.)

Put \(U_\ell=\exp(tu_\ell)\) in rooted fine coordinates and use the flat contact gap; the exact second-order scalar coefficient is the positive form
\[
 {\sf M}_2(u;\chi)=\tfrac12\sum_\ell
        \|d\psi_1(\ell)+{\rm ad}(u_\ell)\psi_0\|^2
      +c^{-1}\|B_0\psi_1+B_1\psi_0\|^2,\qquad
 \psi_1=(D_0+B_0^*c^{-1}B_0)^{-1}
          [(B_1)^*c^{-1}\chi-M_1\psi_0] .
\]
In particular this is the coefficient of \(t^2\), not twice it. The exterior curl of the first square's link vector is exactly \({\rm ad}((du)_p)\psi_0\). For \(d=4\) unit spacing, \(\|dF\|^2\le16\|F\|^2\) on links (the squared maximum momentum in the de Rham complex). The normalized full adjoint trace (mean over the three colors) of \(|{\rm ad}(v)\chi|^2\) is \((2/3)|v|^2\) with \([e_a,e_b]=\epsilon_{abc}e_c\) and Euclidean unit frame. After dividing by the number of coarse sites \(V_c\),
\[
 {1\over 12V_c}\sum_{\rm spin,color}{\sf M}_2(u;\chi)
 \ \ge\ {L^{-3}\over48V_c}\sum_p|(du)_p|^2.
\]
This lower bound does not require an approximate solution for \(\psi_1\).

The actual conditional first-shell body is
\(\nu_F\propto dU\, e^{-\beta S_f(U)} W(U;m)K_\beta(U,1)\), with *all* original tags and the exact auxiliary Pfaffian \(W\). On the open flat chart all tag predictions agree, their probabilities sum to 1, and the positive stationary quadratic form in rooted Haar coordinates is \(H=d^*d+\lambda P^*P\), in the common Wilson/price normalization. On a fixed finite torus the exact Laplace limit as \(\beta\to\infty\), with \(u\sqrt{\beta}\) distributed as \(G_H\), has this covariance \(H^{-1}\). Neither \(\log W\) nor the Haar density enters this leading coefficient: both are smooth and nonzero at flat, and the observable's constant and first-order difference vanish after color trace. All genuine non-flat minima are excluded by the rooted stationary-set argument (flat plaquettes plus straight coarse winding transports fixing all holonomies); the complement of the flat chart has a strict finite-volume gap. The formula actually integrates the Gaussian law of the original tagged push, not an arbitrarily chosen covariance.

For the periodic comparison coefficient there is an explicit volume-uniform lower bound on that Gaussian expectation. The locality of the finite #157 gauge stencil gives \(H\preceq C_{L,J,\lambda}I\) in rooted coordinates: the rooted gauge sets forest links to zero and does not fill missing links by a path. Each plaquette has at least one surviving link because a forest contains no cycle. In a fine torus of side at least 3, its four oriented edges are distinct. Therefore \(E|(du)_p|^2\ge3/C_{L,J,\lambda}\) for every plaquette. There are \(6L^4V_c\) plaquettes, giving
\[
 {1\over 12V_c}\sum_{\rm spin,color}E_{G_H}{\sf M}_2(u;\chi)
 \ \ge\ {3L\over 8 C_{L,J,\lambda}}>0.
\]
This is a bound on leading finite-row coefficients, not by itself a \(\beta\)-uniform finite-volume Laplace remainder.

## Transfer to the original antiperiodic probes and normalized remainder

Let \(q=\pi/n\) on an even coarse time period. At an AP-allowed plane wave, the normalized scalar observable \(A_q\) can be written in lifted row atoms with factor \(e^{iqr_0}\) for the lifted endpoint displacement \(r_0\). Indeed the AP seam rephases each path by \((-1)^j\) for winding \(j\), which is precisely \(e^{iqnj}\); any mixed products of paths are interpreted in the same group algebra before endpoint projection. Compare with the cyclic periodic kernel and the constant probe at \(q=0\). Both have **the same Gaussian law on fine gauge variables**: the pure-gauge \(H\) is independent of the spin-line boundary condition. The grouped \(M^{-1}\) expansion in the audited one-mark estimate gives absolute exponential summability of support cardinality, also after differentiating marks to second order in individual rooted links by a fixed smaller complex tube. Consequently the two quadratic Gaussian coefficients differ by at most \(C_L |q|\): for each lifted atom use \(|e^{iqr_0}-1|\le|q||r_0|\), and the uniform \(H^{-1}\) entry bound from rooted ellipticity (proved at \(h=0\) in the recentered pressure packet) controls each pair contraction. The labelling can be lifted even when a support wraps; no insertion of a periodic fermionic zero mode into the physical AP spectrum is used.

For the actual normalized tagged law, the quadratic approximation is also uniform in finite periods at fixed stage. In the audited recentered expansion at \(V=1\), write \(g=\beta^{-1/2}\) and \(u=gT_K\phi\), with whitening order \(K=O_L(1+|\log g|)\). Color trace makes the first Taylor jet of **each color-covariant lifted atom** vanish. On good short supports its Taylor decomposition has coefficient \(g^2 f_{X,2}(T_K\phi)\), plus remainder \(O_L(g^3R^3|X|^3)\) times the original atom bound. The purely quadratic mark has good rooted norm \(O_L(g^2(1+|\log g|)^a)\) for some fixed integer \(a\); all good unmarked interactions have rooted norm \(O_L(g(1+|\log g|)^{20})\). Multiplying all unmarked interactions by an auxiliary scalar before the connected log and Cauchy-expanding away the constant term bounds the difference between the normalized one-mark coefficient and the independent truncated-product Gaussian reference by \(O_L(g^3(1+|\log g|)^b)\), with an extra inverse polymer price \(b_K^{-1}=O_L((1+K)^4)\); increase \(b\) to cover this. Bad or long clusters with the single bounded mark are \(O_L(g^p)\) for arbitrary fixed \(p>3\), by the original choice of cutoffs with one additional polynomial collar charge, and not by a comparison of unnormalized partition functions. In the reference, removing the product truncation from the quadratic mark changes second moments by \(O_L(g^p)\); replacing \(T_K T_K^*\) by \(H^{-1}\) costs \(O_L(g^p)\) too by the audited whitening residual, with polynomial factors in cutoffs paid by the same choice of \(K\). Bound all Gaussian contractions using the uniform \(H^{-1}\) entry bound and original summable marked row coefficient norm. Thus, with original AP and actual \(Z_F\),
\[
 A_q^{\mathrm{int}}(0)-A_q^{(0)}(0)=g^2 a_{q,n}
                      +O_L(g^3(1+|\log g|)^b),\qquad
 a_{q,n}\ge 3L/(8C_{L,J,\lambda})-C'_L|q|.
\]
This is a local source-normalized estimate, not a simultaneous high-dimensional saddle-ball claim. At \(m=0\), \(A_q^{(0)}=1-\cos q\) and \(W_q^{(0)}=1\) on this axis, while \(W_q^{\mathrm{int}}-1=O_L(g^2(1+|\log g|)^{36})\) by the quadratic traced wave mark. Its contribution to \(A/W-(1-\cos q)\) is \(O_L(g^2(1+|\log g|)^{36}q^2)\); it is negligible at the physical thermal subsequence \(q=\pi/n\) with \(\beta=4\log(Ln)\). Combined with the audited true conditional derivative \(\partial_m\widetilde M\ge.8L\) and the analogous upper derivative \(C_L\) from the reviewed cap disks, this yields
\[
 -C_L/\beta\ \le\ m_{\rm cond}\ \le\ -c_L/\beta<0
\]
there for all sufficiently large \(n\) at fixed literal \(L,J,\lambda\). The lower-order test requires the full unprojected spin/color quadratic covariance before the final trace. It does not identify \(m_{\rm cond}\) with the physical signed tuning, nor make the constants uniform over varying outer geometries.

## What comparison with the #53 threshold is justified

The pinned threshold is #53 at `e06f7e5fc21501a25af30fe8ba3a90ac63f25271`, `n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_dirac_maxwell_edge.md`, Eq. (1):
\[
 b_{\rm pole}=8\int_{[-\pi,\pi]^4}
 \left[\frac{1}{2W(k)}+\frac{2}{D(k)}\right]
 \frac{d^4k}{(2\pi)^4}=-\beta m_{\rm pole}^{(1)},
 \quad W=\sum_i(1-\cos k_i),\quad D=W^2+\sum_i\sin^2 k_i .
\]
The counting theorem requires \(h-m\le b/\beta\) for a fixed \(b<b_{\rm pole}\). The calculation above reaches the *same order* \(-1/\beta\) on an initial conditional mass candidate. It does not locate \(\lim(-\beta m_{\rm cond})\) relative to \(b_{\rm pole}\). In the formula above \(H\) denotes the Hessian of the **actual** \(\beta\)-free energy in whichever Lie basis is used, not the Hessian of the weighted exponent. Writing the Wilson and penalty quadratic forms with their common normalization produces the shorthand \(d^*d+\lambda P^*P\); any constant from a coordinate change is included in \(C_{L,J,\lambda}\). In the Pauli basis used by #53 the actual link derivative is \(2e_a\times\), not \(e_a\times\). Both numerator and covariance must transform between the bases. The \(2/3\) adjoint average above is for the latter bracket-normalized coordinates, with \(H\) taken in those same coordinates.
