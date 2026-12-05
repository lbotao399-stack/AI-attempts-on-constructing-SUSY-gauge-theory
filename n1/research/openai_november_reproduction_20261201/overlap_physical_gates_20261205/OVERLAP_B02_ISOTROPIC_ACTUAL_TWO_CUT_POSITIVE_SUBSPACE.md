# Strict positive isotropic two-cut AP Gram on actual localizations at the prescribed coupling

This is a constructive strict positive two-dimensional sector of the **true finite-cutoff physical isotropic B02 Gram**, not a proof of full graded RP. Use an even isotropic cutoff \(N\) (in particular an admissible even \(N\) subsequence if the draft imposes divisibility), \(\beta_N=4\log N\), fixed Wilson height \(0<\rho<2\), Wilson \(r=1\), actual AP boundary condition, and the massless overlap action with normalization \(\kappa>0\). The claim is for all sufficiently large such \(N\) with explicit bounds in terms of absolute stencil constants and the fixed \(\rho,\kappa\). It is not claimed at \(N=36\) without evaluating those bounds. No primitive object is replaced in the gauge integral.

## Exact law of the two true cut sheets at the nominal pair of half fields

Nominate identity internal links in both halves and integrate **all** crossing temporal SU(2) links at both interfaces. The full Wilson weight gives two independent genuine \(3d\) SU(2) spin-sheet measures, one per cut, with
\[
 d\mu_\beta(U)\propto
  \exp[-\beta E(U)]\prod_{\mathbf x}dU_{\mathbf x},\qquad
 E(U)=\sum_{\langle xy\rangle}(1-\tfrac12\operatorname{tr}(U_xU_y^{-1})).
\]
The other plaquettes are identities. This sheet law is an exact disintegration at the nominated half fields, not equality of the two gauges or absence of fluctuations. Majorana top and two-hole saturations remove the Pfaffian in these raw numerators exactly by the four missing coordinates; \(Z_{\rm phys}\) is the same positive overall normalizer for the physical comparison.

Let \(V=N^3\) and \(Z(\beta)=\mathbb E_{\rm Haar}e^{-\beta E}\). Restricting all \(V\) spins to a geodesic ball around 1 of radius \(\beta^{-1/2}\) gives \(Z(\beta)\ge e^{-CV}c^V\beta^{-3V/2}\), since the plaquette mismatch cost in this event is \(O(V/\beta)\) and normalized SU(2) Haar ball volume is at least \(c\beta^{-3/2}\). Since \(Z(\beta/2)\le1\), convexity of \(\log Z\) gives
\[
 \langle E\rangle_\beta\le\frac2\beta\{\log Z(\beta/2)-\log Z(\beta)\}
      \le C V\log(2+\beta)/\beta .
\]
Each bond has the same expectation by cubic translation and permutation invariance. For a fixed site \(x_0\), the L2 triangle inequality along a path of length at most \(CL\) gives
\[
 \mathbb E_{\mu_\beta}\max_{|x-x_0|\le L}
 \|\operatorname{Ad}U_x-\operatorname{Ad}U_{x_0}\|
 \le C (L+1)^{5/2}\sqrt{\log(2+\beta)/\beta}.
\]
Indeed the adjoint matrices are Lipschitz in unit-quaternion displacement; each bond's squared displacement is a fixed multiple of the energy density, and the expected squared maximum is at most the sum of the squared site discrepancies over \(O((L+1)^3)\) sites. No global max or global true spectral gap is assumed.

## Local comparison of the sign matrix, including its soft tail under the full sheet law

For each genuine realization choose a comparison **flat** reference: replace each sheet, only for comparison, by its independently observed anchor \(U_{x_0}\), leaving the internal identity links. This reference has a global flat temporal holonomy, possibly nontrivial and involving both anchors. The actual fixed-normalization Wilson stencil has \(\|H_W\|\le L_0=|4-\rho|+4\). Fourier decomposition of the reference after flat temporal gauge fixing gives a uniform gap \(g=\min(\rho,2-\rho)>0\), even with holonomy and AP shifts. In detail, writing \(w_\mu=1-\cos p_\mu\in[0,2]\), the squared Wilson symbol is \(\rho^2+2(1-\rho)\sum_\mu w_\mu+2\sum_{\mu<\nu}w_\mu w_\nu\). This is affine in each coordinate separately, so its minimum is at a vertex, with value \((2k-\rho)^2\). The nontrivial holonomy only restricts temporal momenta and cannot reduce that global minimum.

With \(T_A=1-H_A^2/L_0^2\), \(q_M\) the bounded binomial sign polynomial, and \(\eta=1-g^2/L_0^2<1\), use actual finite propagation: \(H\) moves at most one lattice edge, \(T_A\) at most two. A local matrix element of a polynomial of degree \(2M+1\), or of \(T_A^{M+1}\), sees only radius \(C(M+1)\) around its support. Comparing within that radius, telescoping \(T_A^n-T_B^n\) under \(\|T_A\|,\|T_B\|\le1\) costs \(Cn\) times the local cut-link maximum discrepancy. This can be implemented rigorously by replacing all links outside the polynomial support by the flat comparison links in the operator used solely to evaluate that polynomial: the relevant matrix element is unchanged, and now the ordinary global operator-norm stencil comparison uses only the local maximum. For \(q_M\) the bound is \(C(M+1)^2\) times that discrepancy because \(c_n\le1\). For a unit coordinate vector \(v\) in a selected one- or two-site probe packet,
\[
 \mathbb E_{\mu_\beta^{\otimes2}} v^\dagger T_A^{M+1}v
 \le \eta^{M+1}+C(M+1)\mathbb E\Delta_{C(M+1)}.
\]
Here \(\Delta_R\) is the sum of the relevant two local sheet maxima, or just one when the support cannot see the other interface. This uses the exact full-sheet law, not conditioning on a uniform gap. Apply the row-relative bound for \(\operatorname{sgn}(H_A)-q_M(H_A)\), and Cauchy–Schwarz again across the true law. A local overlap matrix entry differs in expected absolute value from its flat-reference entry by at most
\[
 C_\kappa\left[\eta^{M+1}
       +(M+1)^{9/2}\sqrt{\log(2+\beta)/\beta}\right].
\]
For two very distant coordinates the \(q_M\) matrix entry is zero on both fields; the separate local row-tail bounds give the same estimate without evaluating paths across both. Let \(M=\max(1,\lfloor\log(2+\beta)\rfloor)\); at \(\beta=4\log N\), \(M\ll N\), and this error tends to zero. This is enough for a robust raw Gram, not a relative lower bound on any fixed-degree physical ambient propagator.

## A free mixed block with a uniform nonzero coefficient and strict actual cut Gram

At a given cut place the even two-hole color-singlet probe from the narrow control: omit two distinct spin axes from a common \(\gamma_0\) eigenspace at one site adjacent to the cut, summed over equal adjoint colors. Choose the spin chirality separately at the two interfaces. The covariant reflection factor is \(R=-\gamma_0 C\) in the real polarized basis and the physical reverse order cancels the Pfaffian mixed determinant sign exactly as in the narrow calculation. Gauge dependence of the flat comparison within the polynomial ball is only the adjoint parallel transport from the anchor crossing: the neighborhood (including the selected cut but not both complete winding paths) is exactly gauge-equivalent to the free infinite lattice with the original local AP sign. For fixed \(M\ll N\) this equivalence is exact on all sampled polynomial paths. The free spectral tail changes each sign entry by at most \(C_\kappa\eta^{M+1}\), so the reference may be read using the infinite local free coefficient with that extra error. No claim that the full finite-volume reference temporal Fourier modes are untwisted is made.

At zero spatial separation and one temporal step, the free mixed spin block before charge and reflection factors is \(\alpha 1+\zeta\gamma_0\), since all spatial sine terms integrate out by momentum parity, while
\[
 |\zeta|=\kappa\int_{[-\pi,\pi]^4}
 \frac{\sin^2p_0}{\sqrt{(\sum_\mu(1-\cos p_\mu)-\rho)^2+\sum_\mu\sin^2p_\mu}}
       \,\frac{d^4p}{(2\pi)^4}\ \ge\ \frac{\kappa}{2L_0}.
\]
The two projected spin scalars after applying the reflection/charge factors are \(\zeta+\alpha\) and \(\zeta-\alpha\) (up to an overall real orientation or reversal of lag); at least one has magnitude \(\ge|\zeta|\). Choose that eigenspace and both of its spin axes. The on-site free primitive skew restricted within that eigenspace is zero, because the on-site free \(D\) is scalar and \(C\) interchanges the two eigenspaces. The omitted four-coordinate Pfaffian, normalized relative to the top orientation, therefore equals the mixed determinant. For each cut the color sum is \(\sum_{ab}(\operatorname{Ad}U_{x_0})_{ab}^2=3\), independent of its distribution, giving a free reference diagonal at least \(3\kappa^2/(4L_0^2)\). Offdiagonal reference probes at opposite interfaces have temporal separation of order \(N/2\); their mixed reference polynomial entries vanish exactly, with only the exponentially small reference tails remaining. Same-half on-site reference terms still vanish up to that tail.

The actual four-coordinate Pfaffian is a bounded polynomial of degree two in the local overlap entries, independently of the full volume because saturation has already taken place. Thus the expected absolute entry errors above imply that, after division by the positive physical cut top numerator, the **actual** \(2\times2\) cut-averaged Gram has both diagonal values \(\ge 3\kappa^2/(4L_0^2)-o(1)\), and offdiagonal \(o(1)\), all at \(\beta=4\log N\). Strict positivity follows for sufficiently large even \(N\). Both genuine independent adjoint sheets and Wilson weights were integrated; the flat matrices are only the comparison point. Near the nominated half pair, one can exhibit a nonsingular cut (both identity); analyticity and dominated convergence give continuity of the cut Gram, as in the earlier localization certificate. Therefore normalized separately gauge-invariant half-orbit bumps around the nominated identity configuration give a bona fide strictly positive two-dimensional Gram **in the unrestricted isotropic physical finite-cutoff gauge integral** at each such \(N\). The test degree grows with the half volume; localization width may depend strongly on \(N\). This is a real positive subspace, not a lower bound on the unrestricted operator norm of the negative part, not full graded RP, and not a score increase.