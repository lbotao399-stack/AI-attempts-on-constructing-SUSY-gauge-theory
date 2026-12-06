# Native shared-link bivector pressure: exact Wilson-shell monopole, dipole and quadrupole

**Scope corrected in the subsequent audit.** The two-full-chord expansion below applies to the uncentered outer Wilson bivector. For the actual four-pivot outer contrast, see [the corrected pivot and Stein calculation](B085_NATIVE_BIVECTOR_PIVOT_CORRECTION_AND_STEIN_0642.md).

Keep original signed Stieltjes expansion, the actual \(p_A\) or \(D_2\) raw mark, full collar, source contacts, AP shifts and \(Z_A\). Expand the full uncentered outer \(C_2\) and the inner Wilson-modulus \(C_2\) by the exact midpoint plaquette paths. For any ordered pair of such path commutators whose physical plaquettes share a link \(e\), rebase/reorient both plaquettes around \(e\) as in the native one-link Stein formula. Absorb all frame changes, inverse \(q_{0p}\), ordered midpoint factors, resolvents at their independent parameters, spin/source contraction, old contact marks and the scalar \(\mathfrak W=C_{\rm col}w\) into a real matrix \(G(V)\). The contribution is exactly \(q_p^\mathsf T G(V)q_{p'}\); if individual summands are complex, take their real parts. No \(G\) is averaged or frozen before making this identity. This reduction concerns shared-link pairs, not the disjoint or other \(C_1\) branches.

At fixed actual exterior set \(H=\sum_iB_i=h S,\ V=U_eS=v_0+v\), and \(S^{-1}B_i=b_{0i}+\mathbf b_i\). On exteriors permitting any actual strict collar, \(h>0\). With \(s=v_0,\ r=\sqrt{1-s^2},\ v=r\xi,\ \xi\in S^2\), write \(q_i=s\mathbf b_i+r L_i\xi,\ L_i=b_{0i}I-[\mathbf b_i]_\times\). The Wilson factor is \(e^{\beta h s}\); the exact normalized Haar disintegration is \((2/\pi)\sqrt{1-s^2}\,ds\,d\sigma(\xi)\) with \(d\sigma\) probability. All transformed \(G(s,\xi)\) are extended as weighted objects by zero where the original collar is zero. At \(r=0\) the angular decomposition is immaterial.

Define three exact source arrays at fixed \((E,s)\):
\[
 G_0=\int G\,d\sigma,\quad G_{1,k}=\int \xi_k G\,d\sigma,\quad
 G_{2,k\ell}=\int(\xi_k\xi_\ell-\delta_{k\ell}/3)G\,d\sigma.
\]
Writing \(l_{i,k}=L_i e_k\), the full angular integral is
\[
\begin{aligned}
 &s^2\,\mathbf b_p^\mathsf T G_0\mathbf b_{p'}
 +\frac{r^2}{3}\sum_k l_{p,k}^\mathsf T G_0 l_{p',k}\\
 &\quad+sr\sum_k \big[\mathbf b_p^\mathsf T G_{1,k} l_{p',k}
                 +l_{p,k}^\mathsf T G_{1,k}\mathbf b_{p'}\big]
 +r^2\sum_{k\ell} l_{p,k}^\mathsf T G_{2,k\ell}l_{p',\ell}.
\end{aligned}
\]
This follows by expanding the two genuine q's and splitting each second moment into its trace and trace-free parts. All contractions remain in the original order in \(G\), and the exterior Wilson factor, \(s\) integration, Stieltjes parameters, and exterior Haar are unchanged. The arrays are raw signed quantities; they must be integrated before any optional normalization by the one original \(Z_A\). No inverse marked source, collar ratio, or modeled temperature has been introduced.

**Parity obstruction and actionable remainder.** The genuine Haar staple reflection \(V\mapsto V^{-1}\) keeps \(s\), the Wilson conditional and radial Haar factors fixed, and sends \(\xi\mapsto-\xi\). It tests only \(G_{1,k}\) against the odd part of the literal weighted tensor, and leaves both its angular mean and quadrupole from the even part. In particular in the actual exterior with every other link equal to identity, all \(B_i=S=1\), hence \(\mathbf b_i=0\), \(L_i=I\), and for any shell in the strict collar the full two-chord factor is precisely \(r^2 \xi\xi^\mathsf T\). Its monopole is \(r^2 I/3\), invariant under the link reflection and conjugation. More generally a repeated plaquette has \(\sum_k|L_p e_k|^2=3-|\mathbf b_p|^2\ge2\). Thus there is no pointwise odd-curvature cancellation rule for these actual two-chord coefficients, even on a true simple exterior. This does not assert that the original source mean \(G_0\) is nonzero or that no other ordered graph cancels it. It identifies the exact same-law **monopole contraction** that a claimed parity cancellation must control, plus the true quadrupole and other branches. In particular a bound on the angular drift or on the odd source dipole does not estimate the monopole. The finite replay tests the identity for independent, potentially nonsymmetric tensor components rather than claiming to evaluate the complete thermal source.
