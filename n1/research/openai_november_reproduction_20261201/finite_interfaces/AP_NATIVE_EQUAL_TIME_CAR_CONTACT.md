# Native AP control of a fixed-slice CAR contact block

Use the original Wilson–Majorana ordinary AP transfer at \(\beta=4\log N\), in the near-pole strip \(m\ge-.48/\beta\), \(|m|\le C/\beta\). This is a contact estimate for a chosen point-split or contact-completed boundary prescription, not reflection positivity of the literal coincident Berezin product. Its exact source convention is [the original source-transfer theorem, (7)–(16)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md).

## Exact contact, including pairing

Set \(\kappa=1/[2(4+m)]\), and write \(b=B/(2\kappa)=(1+m)I+W_{\mathrm{sp}}\) with \(W_{\mathrm{sp}}=\sum_i [I-(T_i+T_i^\dagger)/2]\) the positive spatial covariant Wilson half-Laplacian. On a physical slice \(a(f)=(2\kappa)^{-1/2}F^{-1/2}c(f)F^{1/2}\), with the corresponding \(a(g)^\dagger\) as the coherent adjoint. The same-type anticommutators are zero. To calculate the mixed one, conjugate by \(F^{1/2}\) and use the anticommutator of \(F^{-1}c(f)F\) with \(c(g)^\dagger\). The annihilation-to-annihilation block of \((\operatorname{Ad}_F)^{-1}\) is \(M=2\kappa B^{-1}\): invert the upper-triangular/diagonal/lower-triangular factorization of \(\operatorname{Ad}_F\) in (13). This argument keeps the Majorana pairing factors. Thus
\[
 \{a(f),a(g)^\dagger\}=f^\dagger b^{-1}g \,I.
\]
Complex coefficient conventions are fixed by the displayed sesquilinear form. The Grassmann source map sends a monomial with all annihilation symbols before all creation symbols to the corresponding operator-ordered monomial. Reordering an arbitrary fixed-order operator word by the CAR produces precisely the same uncontracted term plus finite contact contractions with this kernel and the original permutation signs. For example its quadratic discrepancy for the literal \(\bar\psi(f)\psi(f)\) is still \(-f^\dagger b^{-1}f\,I\), not zero.

## Smooth row compression provides a native quantitative estimate

Take any fixed number \(r\) of covariant normalized rows \(f_j\), each from a smooth bump of spatial radius \(L\) and a fixed-frame color at the root transported along a coordinate-order axial tree. Constant spin components and fixed finite linear combinations are allowed. Use finite Gauge-invariant contractions of the row indices (or gauge-invariant marks) in the physical trace; an isolated colored component need not be physical. Write \(Q_{ij}=f_i^\dagger f_j\), \(K_{ij}=f_i^\dagger b^{-1}f_j\), and \(\lambda=(1+m)^{-1}\). For each snapshot the spectral calculus of \(W_{\mathrm{sp}}\) gives
\[
 0\preceq \lambda I-b^{-1}\preceq\lambda^2 W_{\mathrm{sp}},
 \qquad
 |K_{ij}-\lambda Q_{ij}|
 \le \lambda^2
 \sqrt{\langle f_i,W_{\mathrm{sp}}f_i\rangle\langle f_j,W_{\mathrm{sp}}f_j\rangle}.
\]
The estimate is on the slice covariance, not a many-time inverse.

Cap every spatial elementary face occurring in the padded support of these trees by \(\|1-U_p\|^2\le C_M\log\beta/\beta\). At any polynomial \(L\) the complement has probability \(O(\beta^{-M})\), for prescribed \(M\), under the actual positive AP equal-time law for gauge multiplication observables. This follows from the [all-AP one-face exponential insertion and physical-seam comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md#the-complete-fine-law-on-the-angular-good-event): on the common good event the normalized densities differ by \(1+o(1)\), and the original absolute exceptional mass is exponentially small. Time-slice gauge-only expectations are positive by the original physical transfer trace. The union bound concerns finitely many polynomially growing local boxes, not the whole torus.

At neighboring sites the two axial tree transports differ, after multiplying the link, by a ribbon of \(O(L)\) elementary faces. On the capped event the deterministic difference of the transported unit row is therefore \(O(L\sqrt{\log\beta/\beta})\); add the ordinary bump difference. Using the normalized squared bump and its \(O(L^{-2})\) discrete gradient energy yields
\[
 \langle f_j,W_{\mathrm{sp}}f_j\rangle
 \le C(L^{-2}+L^2\log\beta/\beta).
\]
Off the cap use the uniform operator bound \(\|W_{\mathrm{sp}}\|\le6\). For \(1\ll L\ll\sqrt{\beta/\log\beta}\), the contact compression is consequently close to \(Q\) in the actual native thermal \(L^2\), with scale
\[
 \epsilon_L=|m|+L^{-2}+L^2\log\beta/\beta+\beta^{-M/2}.
\]
For \(L\simeq(\beta/\log\beta)^{1/4}\) this is \(O(\sqrt{\log\beta/\beta})\) after choosing \(M\) large enough. No assumption of independent colors/plaquettes is used. The same proof works for any fixed finite choice of rows with the stated bump/ribbon bounds. For example orthonormal rows at a common root give \(Q=I\) exactly by the unitary parallel transports and normalized bump.

## Fixed-degree words and unequal arcs

Replace only the coefficients of same-slice contact contractions by \(Q\), leaving the exact native uncontracted operators \(a,a^\dagger\), reflection convention, and all permutation signs unchanged. For any fixed degree and family of normalized rows, the difference \(E\) from the exact contact-completed operator is \(O_r(\epsilon_L)\) in both original normalized thermal endpoint norms. Indeed each finite contraction product telescopes in its factors; all kernels are uniformly bounded, as are the remaining half-conjugated operators by the exact source theorem. On the cap the operator difference is \(O_r(|m|+L^{-2}+L^2\log\beta/\beta)\); off cap it is pointwise \(O_r(1)\). Thus \(E^\dagger E\) and \(EE^\dagger\) are bounded by the corresponding positive gauge multiplication envelope, and its expectation has no divided or absolute-Pfaffian normalization. Native spectral log convexity then gives
\[
 \|T^{(N-t)/2}E\,T^{t/2}\|_{\mathrm{HS}}/\sqrt{Z_N}
 \le C_r\epsilon_L,\qquad 0\le t\le N .
\]
Both endpoint orderings are needed for possibly non-selfadjoint words. By Hilbert–Schmidt Cauchy, such an error can be paired with any bounded physical mark in this same AP split without leaving the native normalization. It does not justify discarding the leading contact \(Q\).

The contact inverse itself is stable under any fixed number of uniform bare-mass derivatives at fixed field and fixed rows: \(\partial_m^k b^{-1}=(-1)^k k! b^{-k-1}\); compression differs from \((-1)^kk!\lambda^{k+1}Q\) at the same cap rate since \(0\le \lambda^{k+1}-(1+m+x)^{-k-1}\le(k+1)\lambda^{k+2}x\). This is not a derivative of the integrated AP law or of the other corresponding source operators.

The estimates are genuine one-slice and unequal-arc error controls at the near-pole regulator family. The chosen support radius still shrinks in physical units, and a continuum statement must propagate the actual field rescalings and common hierarchy. In particular the literal fixed-plane Berezin algebra remains obstructed, and no actual common interacting X4 limit or score change has been proved.


## Sharpening: fourth face moments remove the logarithm

In the actual positive AP equal-time slice law each spatial face chord has \(L^4\) norm \(O(\beta^{-1/2})\). This follows by taking the fourth moment in the same normalized all-AP exponential insertion and physical seam comparison: the bounded unscaled chord on the absolute exceptional event contributes only an exponentially small term. For a ribbon \(\mathcal R_{xy}\) of at most \(CL\) faces between neighboring root transports,
\[
 \left\|\sum_{p\in\mathcal R_{xy}}\|1-U_p\|\right\|_{L^4(\nu)}
 \le C L/\sqrt\beta .
\]
This is Minkowski on one original positive time-slice law; it does not assert decorrelation. Square the deterministic row-difference bound (bump gradient plus the weighted chord sum), use \(\|X^2\|_{L^2}=\|X\|_{L^4}^2\), and sum the deterministic weights via Minkowski again. The resulting energy estimate in \(L^2(\nu)\) is
\[
 \big\|\langle f_j,W_{\mathrm{sp}}f_j\rangle\big\|_{L^2(\nu)}
 \le C(L^{-2}+L^2/\beta).
\]
For each compressed contact entry apply scalar Cauchy–Schwarz to the product of the two square roots of energies in its \(L^2\) norm. Hence every fixed-degree contact polynomial difference has operator-norm function bounded in \(L^2(\nu)\) by
\[
 C_r\big(|m|+L^{-2}+L^2/\beta\big),
\]
using telescoping and the same uniform elementary and contact envelopes pointwise. This estimate improves the cap route for both thermal endpoints and, by the already proved spectral log convexity, all unequal arcs. Choosing \(L\asymp\beta^{1/4}\) yields \(O_r(\beta^{-1/2})\). The same replacement applies to the mass derivatives at fixed field and fixed rows. It remains in the near-pole angular strip and does not change the continuum reconstruction gate.
