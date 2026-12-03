# A native low-transfer test for the propagated-current lower scale

Use the positive physical Wilson transfer with the original full padded width-two current mark \(J_\chi\), not a finite angular cofactor or a proxy Euclidean clock. In the disjoint clock range \(3\le k\le N-3\),
\[
 C(k)=\frac{\|T^{(N-k-2)/2}J_\chi T^{(k-2)/2}\|_{\rm HS}^2}{N^3 Z}
\]
is a positive spectral sum with no replacement of the unequal AP arcs. Its logarithm is convex (weighted sums of nonnegative exponentials in \(k\)). Thus \(C(t)\ge C(4)[C(4)/C(3)]^{t-4}\) at \(t=N/3\). A short-clock lower \(C(4)\ge N^{-p}\) and upper \(C(3)\le N^q\) would already imply \(C(t)\ge e^{-O(N\log N)}\). Strict full-current short-clock lower scale is not a consequence of upper absolute cofactor pressure; possible \(E+B\) cancellation matters after the physical transfer integral.

A different sufficient test specifies realizable native test vectors rather than assuming the short Gram. Normalize \(T\) as a positive contraction, scaling the padded mark and \(Z\) consistently. For physical unit \(\psi,\xi\) in the inverse-transfer form domain, let \(h=|\langle\psi,J_\chi\xi\rangle|>0\), \(L_\psi=\langle\psi,T^{-1}\psi\rangle\), \(L_\xi\) similarly. By the spectral Markov inequality, for \(P_\rho=\mathbf1_{\ge\rho}(T)\),
\(\|(1-P_\rho)\psi\|\le\sqrt{\rho L_\psi}\) and likewise for \(\xi\). If
\[
 0<\rho\le\min\!\left(1,\frac{h^2}{4\|J_\chi\|^2(\sqrt{L_\psi}+\sqrt{L_\xi})^2}\right),
\]
the compressed matrix element still has magnitude at least \(h/2\). Thus its Hilbert–Schmidt norm is at least \(h/2\), and retaining only spectral pairs above \(\rho\) gives
\[
 C(t)\ \ge\ \frac{h^2 \rho^{N-4}}{4N^3 Z}.
\]
This test retains both thermal powers and the physical projection. With the native factorization \(T=M_g K M_g\), inverse forms for trial vectors \(\psi=M_g\phi/\|M_g\phi\|\) on the form domain reduce to \(\langle\phi,K^{-1}\phi\rangle/\|M_g\phi\|^2\) (with the chosen transfer normalization). The latter uses exact native Peter–Weyl kinetic weights; it can rule out high-angular trials even when they have good pointwise marks.

Suitable physical low-angular gauge–Fock trial data \(h\ge e^{-C N^3}\) and inverse/mark norm bounds \(\le e^{C N^3}\) would give a volume-exponential lower scale (after accounting for \(Z\)). That could compete with the protected selector's \(e^{-c V\log\beta}\) bad-region bound if a linear-volume list is used and the envelope and signed-normalizer scales are also controlled. No such quantitative projected trial matrix element has been constructed here; the required test is on the complete \(J_\chi\), not an electric-only or free comparator.
