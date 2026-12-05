# Capped weak-field pressure at physical scale and full rank-one conditional coset lower

This proves a genuine bound on the previously missing single-coset scalar, for an explicit weak smooth static Abelian spatial class under the same exact rank-one conditional Wilson law. **Not ambient.** Assumptions: use static spatial links \(V_i(x)=\exp(A_i(x/N)T_3/N)\) with bounded Lipschitz periodic real potentials \(A_i\), that may have nonzero curvature; relative wraps are aligned as in ADJOINT_OVERLAP_COMPACT_WILSON_HARMONIC_SEAM_GRAM.md, so \(K=\lambda e_3e_3^T\). Keep original AP and canonical fixed-resolution source and Pfaffen orientation. Use no extra collar or a unit-plateau collar on this entire weak angular family. Suppose \(\lambda\ge cN\); this holds for the explicit nonflat static family with noncentral spatial winding examined in the seam-Gram note (it also follows directly by summing squared weak Cartan links in this fixed comparison frame if their mean square is bounded below). The physical logarithmic beta gives \(\kappa=\beta\lambda\gg N\).

After the exact two-angle gauge ramps from ADJOINT_OVERLAP_PHYSICAL_SCALE_SCHATTEN_FIXED_COSET.md, the genuine fine link variables are uniformly weak, even over all g,h:
\[
 U_\nu(x)=\exp(a_\nu(x)),\qquad
 \|a\|_\infty\le C/N,\qquad
 \operatorname{TV}(a):=\sum_{x,\nu,\rho}|a_\nu(x+\hat\rho)-a_\nu(x)|\le C N^2.
\]
These are actual link logs in the chosen weak gauge, not Wilson quadratic approximations. The original static spatial log changes by \(O(N^{-2})\) between neighboring sites, and remains so under the bounded smooth ramps along time. At a finite number of angular sheets the gauge transformation may jump, so spatial log differences there cost \(O(N^{-1})\) on \(O(N^3)\) links, still \(O(N^2)\). Temporal spreading divides each angular generator into O(N) steps with increments \(O(N^{-1})\), smooth away from fixed endpoints. Use C2 ramps or charge endpoint jumps to the same bound. Uniform constants hold for each coset representative by taking a logarithm of bounded length in SU(2), no continuous global section needed. A sufficient general weak-gauge pressure condition is just these two displayed bounds.

## Physical-scale cap pressure bound in a general weak-T V gauge

For \(\mu=L_0/N\) with fixed \(L_0>0\), let \(\mathcal P(a)=\log\widetilde F_\mu(a)\) be the **physical-Pf capped log**, \(\ell_\mu(x)=(2m)^{-1}\log(x^{2m}+\mu^{2m})\), \(m\ge3\), and \(\mathcal P=(1/4)\operatorname{Tr}\ell_\mu(L)\) with \(L=\left(\begin{smallmatrix}0&D\\D^\dagger&0\end{smallmatrix}\right)\). I claim uniformly
\[
 |\mathcal P(a)-\mathcal P(0)|\le C N.
\]
Use exact link interpolation \(\exp(s a)\). Every interpolating Wilson kernel differs from free AP by \(O(N^{-1})\) and retains its genuine physical-branch gap; the doubled overlap retains the actual low count \(C(1+Nu)^4\) by sign perturbation and singular minimax. Wilson contour functional calculus and bounded coordination yield \(\|\partial_s^j L\|\le C_j N^{-j}\), \(j=1,2,3\), with no finite-volume Pf lower assumption. The cap roots \(z\) are nonreal at distance comparable to μ. For the resolvents \(R_z=(L-z)^{-1}\), the true singular count gives \(\operatorname{Tr}|R_z|^j\le C_j N^4\) for j=1,2,3; the dyadic sum of \(u^{-j}\) is integrable below the four-dimensional counting exponent. Differentiating \(\log|\det(L-z)|\) three times and applying Schatten Hölder to terms with j resolvents yields \(|\partial_s^3\mathcal P(s a)|\le C N\), since the product of operator derivatives contributes \(N^{-3}\). The first derivative at free is zero by exact global SU(2) color invariance: one adjoint Lie insertion has no invariant linear trace. It remains to bound the true quadratic term without a spurious \(N^2\) volume term.

## Uniform first moment of the actual free capped Hessian kernel

At free AP the actual quadratic form is a periodic translation-invariant convolution on oriented link labels:
\[
 \mathcal P''_0[a,a]=\sum_{x,y,\nu,\rho,\alpha}
 a_\nu^\alpha(x)\,K_{\nu\rho}(x-y)\,a_\rho^\alpha(y).
\]
Global adjoint color symmetry makes the kernel proportional to the invariant real color metric, so the same \(K_{\nu\rho}\) serves every \(\alpha\); signs on AP wraps are kept through the unitary signed translation and cancel in the gauge-invariant quadratic functional. Bounded small shifts from oriented link endpoints are harmless below.

For physical-scale free cap roots, the actual doubled Dirac resolvent satisfies
\[
 |R_z(x,y)|\le C[(1+d(x,y))^{-3}+N^{-3}].
\]
One direct proof uses the translation Fourier symbol: the free physical branch has \(\|\partial_p^\gamma R_z(p)\|\le C_\gamma(|p|+\mu)^{-1-|\gamma|}\) near zero, via the inverse derivative identity, and uniform bounds away from the only physical zero. A dyadic smooth partition down to scale μ and integration by parts gives infinite Fourier coefficients bounded by a sum of \(C u^3(1+u|x|)^{-M'}\) for dyadic \(u\ge\mu\), including the smooth μ-ball. This is \(C(1+|x|)^{-3}\) for |x|≤1/μ and \(C\mu^3(1+\mu|x|)^{-M'}\) otherwise, with M' arbitrarily large. Exact signed AP periodization, by absolute summability, yields the displayed finite-grid bound; no AP images are dropped. The gapped Wilson resolvents and gamma factors in the local overlap derivative are exponential, so their dressing preserves this decay.

The true second derivative consists of a single coincident link second variation, terms with two link insertions joined by a Wilson-only bridge, and terms with two dressed cap-resolvent bridges (from differentiating the capped log). The coincident term is local, the Wilson-only bridge yields exponential decay after multiplication by the remaining bounded cap kernel, and the last terms have kernel bounded by the product of two \(O((1+d)^{-3}+N^{-3})\) bridges. Hence
\[
 \sum_{z}(1+d(z,0))\,|K_{\nu\rho}(z)|\le C
\]
uniformly, since the periodic four-dimensional shell count is \(O(r^3)\), and \(r^3 r r^{-6}\) is summable. The \(N^{-3}\) periodic tails obey the same padded bound on a finite torus. This proves the needed locality of the **quadratic Hessian**, not locality of the raw massless cap inverse in an arbitrary field.

Replace \(a_\rho^\alpha(y)\) by \(a_\rho^\alpha(x)\) in the quadratic form. Telescoping along a shortest coordinate path and summing over translations gives error
\[
 C\|a\|_\infty\operatorname{TV}(a)\sum_z d(z,0)|K(z)|
 \le C N .
\]
The residual coincident replacement is exactly governed by the zero-momentum matrix \(\widehat K(0)=\sum_z K(z)\).

## Exact cancellation of the leading constant-mode UV coefficient

To estimate \(\widehat K(0)\), test constant links with the same Cartan color in all four directions. They are exact commuting holonomies, so the cap log is the actual AP free momentum sum with twists \(\phi_\nu=2N a_\nu\) in charged colors (neutral color unchanged). For the scalar free cap log symbol \(f_\mu(p)\), \(\|\partial^{8}f_\mu\|_{L^1}\le C\mu^{-4}\): near the physical zero this follows from \(|D(p)|\asymp|p|\) and the analytic high-power cap, with derivatives \(O((|p|+\mu)^{-8})\); away from the zero it is bounded. The exact four-dimensional Fourier alias expansion of the \(N^4\)-node torus sum implies its Hessian in the **global twist angles** is bounded uniformly:
\[
 C N^4 N^{-8}\mu^{-4}
 \sum_{\ell\in\mathbb Z^4\setminus0}|\ell|^{2-8}\le C.
\]
The AP shift contributes only the signed phase to each alias. Passing back to constant link amplitudes costs at most \(C N^2\), and dividing by \(N^4\) sites gives \(\|\widehat K(0)\|\le C/N^2\). Global color symmetry makes these commuting tests sufficient to bound the quadratic coefficient for all color components; only the quadratic kernel is at issue. For the actual weak field, the coincident replacement is then \(O(N^{-2}\sum_x|a(x)|^2)=O(1)\). Together with the O(N) error and O(N) third remainder this proves the pressure bound. This is a direct leading local counterterm calculation using a genuine constant-holonomy determinant; no unknown leading pressure term has been assumed common.

## Transfer to the full actual rank-one conditional coset law

The actual fine/canonical scalar cap comparisons from the physical-scale fixed-coset proof hold with the same \(\mu=L_0/N\), including exact zeros for the top upper: \(T_b(g,h)\le C\widetilde F_\mu(g,h)\) by its true rank-r contact. On a fixed inner coset cap \(\theta\le\theta_0/2\) and AP-good h interval, the true raw Pf is at least \(c\widetilde F_\mu(g,h)\) by the coarse-scale gap and actual low count. The new pressure bound compares each capped weight to the single free pressure by \(e^{\pm CN}\). Thus the **actual top-tilted** probability of \(\theta>\theta_0\) is bounded by
\[
 C\exp[2CN-c'\kappa],
\]
using the exact matrix-Fisher tail/inner mass and the fixed Haar mass of the good h interval (also \(T_b\ge a_b^{r/2}|\operatorname{Pf}D|\) there). Since \(\kappa\ge cN\log N\), almost all this full conditional top mass is eventually in the small coset sector. The cutoff-uniform fixed-coset canonical Pf/top lower and associated retained spectral good event then transfer to the full conditioned SU(2) angular law with its true Wilson polar weight: integrate the fixed-coset lower over the inner cap, using the newly justified true top mass there. No extra Pf normalization, near-Haar approximation, or source deletion enters. Real sign positivity is the admitted original overlap orientation; otherwise the comparison is for absolute Pf. The original finite Gaussian \(T_b\exp(\chi^T CD_b\chi/2)\) still supplies all retained ordered minors.

This does not assert that these weak bounded-T V gauge fields and aligned relative wraps are typical of the ambient Wilson law, nor compare unconditioned full-block histories, nor score closure. It supplies the actual coset pressure and full conditional angular comparison on the explicitly specified smooth weak static nonflat class.
