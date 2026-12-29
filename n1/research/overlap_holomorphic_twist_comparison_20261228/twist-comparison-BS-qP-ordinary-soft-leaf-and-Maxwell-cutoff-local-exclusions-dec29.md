# Ordinary qP covariant cutoff: two local external-response exclusions

This is a source-specific auxiliary ordinary continuum observation at a fixed shell profile, not an actual lattice high-grade theorem. Continue the selected qP local-current split and raw conventions of the prior ordinary sequential, gauge and spin heat-domain notes. Neither a nonzero ordinary total nor the physical weak2 number is asserted.

## 1. Soft external leaf

For \(D_0 X=0\), an actual first variation of a covariantly on-shell external field solves \(D_0\delta X=-V X\), where \(V=\delta D\); fix the common homogeneous solution/outer normalization independently. The exact identity \(e^{-a(-D_A^2)}X_A=X_A\) on such a field means that differentiating the external heat normalization and the external field together restores this actual equation. Compare the proper uncut response \(-S_0 V X\) with the independently heat-cut \(-S_a V X\), \(S_a=-D_0\int_a^\infty e^{-tK_0}dt\). Their difference is
\[
 D_0\int_0^a e^{-tK_0}VX\,dt .
\]
This is not the two-internal-hard-line derivative from the preceding yu,uv note. For the yv,uv local-current branch, \(V X\) is a linear gamma matrix times the product of the two exterior homogeneous jets and the fixed radial shell profile. The two jet polarizations used in the selected three-spin test are the mutually null duals \(p_n,p_m\), so with profile identically one near the collision their product is harmonic. Near the root the difference thus has exactly the polynomial part \(aD_0(VX)\), and an exponentially small Gaussian remainder from the positive distance where the profile differs from one. This follows by heat convolution of a polynomial and the tail bound with fixed compact shell and polynomial growth. The prior independently enumerated yv,uv angular test vanishes separately for derivative of the product polynomial and for radial derivative times its coordinate, and for every outer Gaussian derivative pair power. Consequently the literal local polynomial correction above cannot contribute to this selected component. It is not a proof about the actual relative EOM correction, external source truncation or changed lower field coefficients.

## 2. Regulated Maxwell contact, fixed radial shell

In the prior ordinary current spectator decomposition \(B=-4s f\gamma X+\partial H\), the local part follows from \(\Delta G=-\delta\). For the independent scalar UV/IR heat kernel from the preceding note, put
\[
 \rho_\epsilon(x)=\pi^{-2}\epsilon^{-4}e^{-|x|^2/\epsilon^2},\quad
 G_{\epsilon,\Lambda}(x)={e^{-|x|^2/\Lambda^2}-e^{-|x|^2/\epsilon^2}\over4\pi^2|x|^2}.
\]
Exact differentiation at positive radius and smoothness at zero give
\(\Delta G_{\epsilon,\Lambda}=\rho_\Lambda-\rho_\epsilon\). Hence the local term in this specific Maxwell split is
\[
 B_{\epsilon,\Lambda}^{\rm local}
 =-4s\,(\rho_\epsilon-\rho_\Lambda)*(f\gamma X).
\]
It must not simply be replaced by the original contact at finite cutoff. Here take \(f\) fixed smooth compact radial, identically one on a fixed collision neighborhood, and \(X_k\) a homogeneous harmonic polynomial of degree \(k\) (the selected external jet). The UV convolution of the whole polynomial \(X_k\) equals \(X_k\) exactly, since its finite heat series has no Laplacian terms. On a smaller collision neighborhood the difference \(\rho_\epsilon*((f-1)X_k)\) and every fixed number of derivatives are exponentially small in the squared fixed collar distance divided by \(\epsilon^2\), up to polynomial powers of \(1/\epsilon\). Thus the regulated Maxwell contact has precisely the same UV local polynomial there to all orders, and cannot produce an additional local power or logarithm by multiplication with any of the fixed finite heat-regularized primitive derivatives (whose absolute magnitudes grow at most polynomially).

For the IR contact, the Gaussian convolution of the compact \(fX_k\) has the form \(\Lambda^{-4-2k}X_k(y)\) times a smooth radial function of \(y/\Lambda\) with uniform fixed derivative/polynomial-Gaussian bounds, for large \(\Lambda\). To prove this, factor \(e^{-|y-z|^2/\Lambda^2}=e^{-|y|^2/\Lambda^2}e^{-|z|^2/\Lambda^2}\exp(2y\cdot z/\Lambda^2)\). Sphere orthogonality of \(X_k\) annihilates degrees less than \(k\) and of wrong parity, and each remaining rotationally covariant polynomial is \(X_k(y)|y|^{2j}\) with absolutely convergent coefficients bounded by compact support and exponential series. Therefore on any fixed bounded source region the IR contact tends to zero with all fixed derivatives. In a simultaneous cutoff limit this suppression defeats any fixed polynomial UV bound by choosing \(\Lambda\) sufficiently large relative to \(\epsilon^{-1}\), or in the iterated limit \(\Lambda\to\infty\) first. This does not automatically prove a full far-loop bound: there may be long outer integrations, spectator polynomial growth and a different IR-source completion. Such a bound must use the original common proper forest and actual external profiles. Nor does the local Maxwell statement eliminate the separately differentiated longitudinal source.

Thus the previously obtained intermediate bracket \(-5/108\) is not by itself repaired by an arbitrary local UV Maxwell contact or by this literal harmonic soft-leaf derivative. The remaining finite proper-source and external/IR response, complete covariance Ward restoration and lattice high marked read are still essential. No counterterm chosen by matching a target.
