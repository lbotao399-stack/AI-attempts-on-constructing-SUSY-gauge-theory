# Native AP pole tubes: four-detuning integrated Ward cofactor budget

**Scope.** Fix a canonical finite spatial torus and even AP time \(T\). Work in a sufficiently small compact subchart of a regular flat toron with charged adjoint spatial holonomies equal to 1 and charged temporal holonomy equal to \(-1\). The gauge weight is the original capped Wilson Haar density, not a new conditional exterior model. Claims below are local and no constant is asserted cutoff-uniform.

After full tree gauge use smooth coordinates \((z,u,y)\) near the flat manifold, with \(z\) on the compact common color-axis chart, \(u\in\mathbb R^4\) the charged holonomy detunings (three spatial and one temporal), and \(y\in\mathbb R^q\) a normal coordinate. In a regular noncentral toron stratum the Wilson action is Morse–Bott: its Hessian is the squared covariant cellular curvature map, and the charged first cohomology vanishes by contraction along the nontrivial temporal holonomy. Toral cohomology has four angular directions. Thus action \(S\ge c|y|^2\) and Haar chart Jacobian and the smooth original collar are bounded. A local SU(2) gauge lift does not change any adjoint soft eigenvalue. Finitely many such local coordinate charts suffice on a compact regular resonance component.

At \(y=0\) the native AP Fourier phases plus charged shifts give momenta near zero equal, up to signs, to the corresponding \(u_\nu/L_\nu\). In the negative-mass-one overlap stencil, \(|D|^2\) is a positive quadratic form in small \(p_\nu\) to leading order. There are eight soft complex states (two charged colors times four spin components), hence four skew singular pairs. Every other mode is separated for this fixed geometry. Smoothness of the gapped Wilson sign and singular-number min–max imply: the four soft singular values are at most \(C(|u|+|y|)\); for \(|u|\ge C_0 |y|\) they are at least \(c|u|\); hard singular values remain at least \(g_*>0\). For \(|m|\le\eta\), \(|D_m|^2=m^2+(1-m^2)|D|^2\succeq|D|^2\), and its four soft singular values are at most \(C(|u|+|y|+\eta)\).

Use smooth \(E=[\eta^2/(D^\dagger D+\eta^2)]^2\), \(F=I-E\), with the original double-soft Ward congruence. It applies to this \(F\) without changing the mark or contact, and \(\|F D_m^{-1}\|\le C/\eta\) because for \(\lambda\ge0\), \(F(\lambda)\le \min(1,2\lambda/\eta^2)\). Let \(\ell_\sigma=\operatorname{Tr}W_e E_\sigma^2\), with the prior actual edge weight. In \(|u|\ge C_0 (|y|+\eta)\) both localized chiral traces are \(\le C(\eta/|u|)^8\) by the singular lower bound; everywhere they are \(\le C\). For the original cofactor envelope \(P_{r+1}(D_m)\), \(0\le r\le3\), removing the \(r+1\) smallest pairs leaves \(3-r\) soft factors, so
\[
P_{r+1}(D_m)\le C (|u|+|y|+\eta)^{3-r}.
\]
At fixed \(y\) the inner strip integral over \(u\) of \(P_{r+1}\sqrt{\ell_+\ell_-}\) is at most \(C (|y|+\eta)^{7-r}\) by codimension four. Outside this strip its integral is at most
\[
C\eta^8\int_{C_0(|y|+\eta)}^{u_0} v^{3}v^{3-r}v^{-8}\,dv
\le C\eta^{7-r}.
\]
A missing/empty outer interval contributes zero. Gaussian normal integration in the true measure now proves
\[
\int_{\mathrm{tube}} e^{-\beta S}\chi_{\rm collar}
P_{r+1}(D_m)\sqrt{\ell_+\ell_-}\,d{\rm Haar}
\ \le\ C\beta^{-q/2}\bigl[\eta^{7-r}+\beta^{-(7-r)/2}\bigr],
\qquad 0\le r\le3,\quad\beta\ge1 .
\]
A bounded nonnegative factor multiplies the right-hand side by its tube supremum. For the literal degree-\(2r\) original signed wedge \(J^\wedge_V\), keep it inside the Berezin insertion, and estimate the residual \(E X E\) by the established raw cofactor projective bound with the original \(\|J^\wedge_{V,[2r]}\|_\pi\) and edge derivative norm. Taking a supremum only in this upper estimate permits the displayed local bound times that actual original norm; the coefficient \(J^\wedge_V=\tau_u(V)J_t-\tau_t(V)J_u\) has not been replaced or presumed positive. The second history can then be integrated separately with its unchanged weight if its original supremum envelope is integrable (automatic at fixed finite geometry for bounded raw source data). No signed normalization or cancellations are assumed.

For a purely regular tube whose other interior contains a nonresonant flat patch with positive collar, its local unsigned Haar–Wilson normalization is at least \(c\beta^{-q/2}\); this only turns the formula into a normalized local positive bound, not a signed Ward-relative estimate. For \(r\ge4\), the same argument takes cofactor power zero and yields \(C\beta^{-q/2}[\eta^4+\beta^{-2}]\); deleting all soft pairs gives no additional small factors. No conclusion holds on an arbitrary complement of the tube; no control at growing cutoff \(\beta=4\log N\) follows from the fixed-geometry constants. This controls the integrated singularity responsible for the actual flat-AP pointwise obstruction without contradicting it.
