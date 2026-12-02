# Gap-weighted folded spin matching

Work in a positive coherent AP transfer representation at the original clock, with one original and one coherent-reverse entry in each unequal-energy pair. Let \(\nu_\pm\) be its positive spin measures with both arc weights \(w_{\rm dom}+w_{\rm sub}\) included. For \(\omega>0\) write \(s=\sinh\omega\), \(r=\tanh(h\omega)\), \(G=\int sr(d\nu_++d\nu_-)\), \(A=\int s(d\nu_+-d\nu_-)\). Any gap-zero piece makes no contribution to these slope integrals. With a common dominating measure set \(p=d\nu_+/d\lambda,\ q=d\nu_-/d\lambda\). Direct Cauchy gives
\[
|A|^2\le G\,\int \frac{s}{r}\frac{(p-q)^2}{p+q}\,d\lambda.
\]
If \(f_\pm\) are fiber amplitudes of norms \(\sqrt p,\sqrt q\), measurable fiber isometries into a common space give
\[
\frac{(p-q)^2}{p+q}\le2(\sqrt p-\sqrt q)^2
\le2\|U_+f_+-U_-f_-\|^2.
\]
Thus a bound on the integrated mixed source Gram can pay the polarization. This does not require a hard gap; \(s/r\) extends continuously to \(1/h\).

Exact pairwise spin matching can be too restrictive. Let \(\pi\) be any subcoupling of the two spin measures and \(\rho_\pm\) the positive unmatched marginals. Then
\[
|A|\le \int|s(\omega)-s(\omega')|\,d\pi
+\int s\,d(\rho_++\rho_-).
\]
On \([0,\Lambda]^2\), the first term is at most \(\cosh\Lambda\int|\omega-\omega'|d\pi\). The measures need not have equal total mass. If either criterion yields \(|A|\le(1-\delta)G\), the [native scalar slope bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/spectral_reader_slope.md) converts it into \(G-|A|\ge\delta W/(2c_2)\) at the heavy endpoint, provided the folded representation describes those same readers.

A Clifford flip acting only on spin indices cannot supply the needed mixed term. In a joint basis of energy and spatial inversion, the source covariance \(PT\chi_aP^{-1}=i(\gamma_0)_{ab}T\chi_b\) makes the inversion-character ratio fix the spin of each ordered pair. The two spin amplitudes at a fixed pair have zero overlap. A native construction must compare different inversion sectors or aggregate at the level of gap measures. Neither native comparison is established.
