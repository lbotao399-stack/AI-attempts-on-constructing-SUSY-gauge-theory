# Every-other-bond staple replacement on one native line

The sparse [staple substitution](RG_NATIVE_TRANSPORTED_CURVATURE_CANCELLATION_FRONTIER.md) can also replace a positive density of bonds on **one** straight line on the important \(m=-.48/\beta\) history. Pick every other longitudinal link on a segment (avoid a shared endpoint across a torus wrap). Each transverse three-dimensional slice then contains at most one removed-link endpoint, and no two removed links share a plaquette. All transverse links survive.

Write \(W_{\mathrm{ret}}\) for the Wilson half-Laplacian retaining unmodified bonds. If \(g\) is the norm of a site color-spin section on a transverse slice, finite Fourier Cauchy–Schwarz after separating the constant gives
\[
 |g(0)|^2\le(1+\eta)G_3(N)\sum_{e\ {\rm transverse}}|d_e g|^2+
 (1+\eta^{-1})N^{-3}\|g\|^2,\quad
 G_3(N)=N^{-3}\sum_{p\ne0}\frac{1}{4\sum_j\sin^2(p_j/2)} .
\]
A removed positive half-link form is at most the sum of the two squared endpoint norms. Use at most one such point per transverse slice and the diamagnetic inequality for every retained link. For *any completion* this bounds
\[
 W_{\rm full}\preceq[1+2(1+\eta)G_3(N)]W_{\rm ret}
   +(1+\eta^{-1})N^{-3} I .
\]
The same bound holds with the AP phase in the Wilson form, since its unitary link factors disappear from the scalar norm estimate.

For constants, \(G_3(\infty)=\int_0^\infty[2\int_0^{1/2}e^{-4t\sin^2(\pi x)}dx]^3dt\). A directed left sum on \([0,100]\) with \(dt=1/128,dx=1/1024\) gives \(<.255\). It was checked with \(2^{40}\)-scaled integers: lower bound the sine using rational \(\pi>3.141592653589793\) and the alternating Taylor through degree seven; square down; upper bound \(e^{-u}\) for each time step with the alternating Taylor through degree six and multiply up. The computed left sum upper bounds the integral, and is \(<.253822\). The tail is \(<.017402\) from \(\sin\pi x\ge2x\), followed by a Gaussian integral. Ordinary Riemann convergence away from zero, and the uniform near-zero shell bound \(O(\delta)\) using \(1/|p|^2\), show \(G_3(N)<.28\) eventually.

Call an exterior admissible if it has at least one angular-good completion with \(W_{\rm full}\succeq .77/\beta\). This is an exterior event (compact-fiber existence for the closed inequality suffices); the inadmissible original configurations lie in the previous angular bad set. With \(\eta=.01\), the preceding inequalities imply \(W_{\rm ret}\succeq .49/\beta\) for large \(N\), since \(.77/[1+2(1.01)(.28)]>.491\) and the \(N^{-3}\) term is negligible. \(W_{\rm ret}\) is identical for all pivot fillings, so the whole admissible fiber is positive at \(m=-.48/\beta\). The native site Green argument supplies bounded one-link log-Pfaffian oscillation and slope there (use a smaller positive accretive margin).

Choose the actual exterior-staple maximizers on that fiber and exclude weak staples with the same absolute estimate. Since the active links share neither endpoints nor plaquettes, the original path residual has the exact conditional-drift/martingale estimate \(O(J/\beta+J^2/\beta^2)\) in squared norm. Now \(J\asymp\ell\) rather than \(\ell/\sqrt\beta\): for \(\ell=o(\beta)\) a positive fraction of links may be replaced by the local polar staples with vanishing error in good-fiber \(L^2\) and original signed absolute control of discarded exteriors. This is a denser operation than the previous construction (not a greater maximum path length). Its proof is for a single line; the retained-form estimate has not been extended to a network of transverse directions or to the fixed \(m=-1/2\) endpoint. No proof-gate credit.

## Four sides simultaneously using disjoint transverse cubes

Take a spatial square with \(\beta^{1/3}\ll\ell\ll\beta\). Replace alternate bonds only in each side's middle half. For each selected endpoint use a transverse three-dimensional Neumann cube of side \(L\asymp\ell/10\), centered on it and held at its longitudinal coordinate. On a given side these cubes lie in different transverse slices. Opposite sides are separated by \(\ell\); on adjacent sides the longitudinal middle-half positions lie away from the other side's narrow transverse collar. Thus all these cubes are disjoint, and all their transverse bonds are retained. The sum of their diamagnetic forms is bounded by the retained form once, exactly as for a single line. The open cubes can be placed without wrapping for \(\ell=o(N)\).

The zero-mode-deleted scalar Neumann Green diagonal at the center tends to \(G_3(\infty)\). One way to verify the limit: the fixed-time heat diagonal tends to its full-lattice value by the walk expansion and increasing distance from the boundary. The Neumann cosine modes have uniformly \(O(L^{-3})\) squared diagonal weight and eigenvalues bounded below by \(c|k|^2/L^2\). Thus the centered heat diagonal is bounded by \(C(1+t)^{-3/2}\) for \(t\le L^2\) and by \(C L^{-3}e^{-ct/L^2}\) afterwards. These bounds justify integration and give the same eventual \(G_{\mathrm{cube}}<.28\). The constant part of the summed point estimate now costs \(O(L^{-3})I=o(\beta^{-1})I\), by disjointness and the lower scale condition. Thus the same \(W_{\rm ret}\succeq .49/\beta\) eventually holds on any admissible exterior, and the unmodified Pfaffian is positive throughout the four-side pivot fiber at \(m=-.48/\beta\).

The common rounded-staple square, formed from the actual exterior staple maximizers and all original nonpivot factors, has an error in good-fiber mean square \(O(\ell/\beta+\ell^2/\beta^2)\) by the path martingale bound, either around the full loop or by summing the four side comparisons. The original bad exterior remains under absolute vacuum control. This gives a stable same-history coarse substitute beyond the short deterministic curvature scale \(\beta^{1/4}\), but does not say that the substitute or original square concentrates at identity.
