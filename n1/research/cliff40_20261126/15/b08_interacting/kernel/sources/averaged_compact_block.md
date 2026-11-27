# An exact compact averaged gauge kernel and its uniform free family

**24 November 2026. Wilson–Majorana; new auxiliary block, with no score claim.**

The original compact Wilson integral, all adjoint Majorana variables and every
source coefficient are unchanged. The construction below inserts normalized
probability kernels; it does not identify the result with the old deterministic
thin-path pushforward. The old C05–C06 proofs remain valid for their old map. If desired, insert the
old ordered-product Haar disintegration first, keep its old coarse links as
auxiliary integration variables, and insert (1) on the original fine links;
subsequent integration of the old coarse variables returns exactly the new
block. Thus the old theorem can coexist with this auxiliary construction,
but it is not being relabeled as a theorem about the new marginal.
The all-depth estimate in Section 4 concerns the complete quadratic reference
of this new map. The nonlinear C11 integration theorem is still required.

## 1. The paths and the normalized compact kernel

A block of side `b` has root `bX` and offsets
`r in {0,...,b-1}^4`. Use the increasing-coordinate path from the root to each
offset, denoted by `tau(X,r)`. For a coarse edge in direction `mu`, define a
path from `bX` to `b(X+mu)` by following `tau(X,r)`, then the `b` straight fine
edges in direction `mu`, then the reverse of `tau(X+mu,r)`. Its exact ordered
SU(2) transport is denoted by `P(X,mu,r;U)`. Paths may cross the temporal seam;
gauge transport itself is periodic. The Majorana spin-structure signs remain
in the separate fermion kernel.

Fix `kappa>0` and `g>0`. For a single coarse link `bar U`, define

\[
 K_{b,\kappa,g}(\bar U\mid U)
 =\frac{\exp\!\left[
 \frac{4\kappa}{g^2b^4}\sum_r
 \frac12\operatorname{Tr}(\bar U^{-1}P(X,\mu,r;U))\right]}
 {\displaystyle\int_{SU(2)}dV\,
 \exp\!\left[
 \frac{4\kappa}{g^2b^4}\sum_r
 \frac12\operatorname{Tr}(V^{-1}P(X,\mu,r;U))\right]}.
 \tag{1}
\]

Haar measure has total mass one. For SU(2) the displayed traces are real.
The denominator is strictly positive on every compact configuration,
including configurations for which the arithmetic matrix average of the paths
vanishes. No matrix is replaced by its polar part and no logarithm or chosen
mean group element enters (1). For every fine configuration,

\[
 \int d\bar U\,K_{b,\kappa,g}(\bar U\mid U)=1.
 \tag{2}
\]

Use the product of (1) over all coarse edges. Each path has the same endpoints,
so under arbitrary fine gauge transformations its transport changes by the
left root rotation and the inverse right root rotation. Haar invariance then
proves covariance of the kernel under the induced root gauge transformations.
The denominator remains part of the exact local interaction. It cannot be
replaced by its value at the trivial field.

The exponent is a sum over paths contained in the union of a bounded number of
neighboring `b`-cells. For the repeated block we use `b=3` at each step, so this
support has a step-independent diameter in the current lattice units.

## 2. Every physical coefficient and the repeated Majorana contact

Multiply the original Wilson–Majorana integrand by this normalized gauge
kernel and by the already normalized full Majorana kernel

\[
 3^{-6V_c}\exp\!\left[
 -\frac32\left(\chi-\frac{Q(U)\lambda}{\sqrt3}\right)^T
 C\left(\chi-\frac{Q(U)\lambda}{\sqrt3}\right)\right].
 \tag{3}
\]

The complete original source polynomial is retained inside the integral.
Integration over `bar U` and `chi` returns that polynomial exactly: (2) and the
Grassmann translation proving the normalization of (3) are identities before
integrating any original variable. Thus the equality is coefficientwise,
including saturated sectors, signed source-free densities and original
spectators. It does not divide by a physical Pfaffian.

At fixed fine gauge links, the first-step fine Majorana integration is exactly

\[
 \begin{aligned}
 &3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}
 \exp\!\left[-\frac12\chi^TCD'\chi
 +\sqrt3\,\eta^TF L^{-1}Q^\dagger\chi
 -\frac12\eta^TF L^{-1}C^{-1}F^T\eta\right],\\
 &L=D_W+Q^\dagger Q,\qquad
 D'=3-3QL^{-1}Q^\dagger .
 \end{aligned} \tag{4}
\]

The new gauge kernel multiplies (4). The same complete fine inverse bound
`||L^{-1}||<=2592` applies on `|m|<=1/2592`, because the operator and its
coisometry are unchanged at this step.

At subsequent steps use the same construction with the current gauge links.
For each fixed list of intermediate gauge fields every fermion average is a
coisometry and preserves `C` and `gamma_5`. Their product is also a coisometry.
Completing the normalized Gaussian kernels gives mean `3^{-j/2}` times that
product applied to the original field. Its contact covariance is exactly

\[
 \frac13\sum_{s=0}^{j-1}3^{-s}C^{-1}
 =\frac{1-3^{-j}}2 C^{-1}.
 \tag{5}
\]

The intermediate compact gauge variables and all their normalized kernels
must still be integrated. In particular the product coisometry in (5) is not
silently replaced by a direct original-link forest average. Equations
(2)–(5) establish the complete coefficientwise identity of this new auxiliary
block. They do not by themselves transfer the old conditional Haar-supremum
norm bound: the new reference Haar pushforward has a different marginal.

## 3. The derivative of the new block

Use the Wilson quadratic normalization
`S_W^{(2)}(A)=1/2 ||curl A||^2`. Write fine links as
`exp(i g A dot sigma/2)` and a coarse link as
`exp(i g bar A dot sigma/2)`. Let `s_b A(X)` be the arithmetic average of the
line integrals along the root paths `tau(X,r)`. The arithmetic mean of all path
line integrals is

\[
 (B_bA)_\mu(X)
 =\frac1{b^4}\sum_r\sum_{t=0}^{b-1}A_\mu(bX+r+t\mu)
 +s_bA(X)-s_bA(X+\mu).
 \tag{6}
\]

Expansion of the exact trace in (1), with the displayed Pauli normalization,
gives `1-g^2|bar A-path A|^2/8` at second order. The normalization denominator
cancels the variance of the path means. Hence the full Gaussian limit of the
conditional kernel has mean (6) and covariance `kappa^{-1}` on every coarse
edge and all three color coordinates. In unscaled fields the covariance is
`g^2/kappa`.

For a closed coarse current `J`, meaning that its discrete divergence is zero,
the last two terms of (6) cancel in its pairing with `J`. This is an identity
on gauge-invariant tests, not a restriction on the gauge-field integration.
Also require that the directional sums of `J` vanish, so constant flat modes
do not contribute to that observable. They remain present in the complete
Gaussian numerator and denominator. A temporary positive regulator on the
full Hessian can be taken to zero after taking their ratio, exactly as in the
preceding thin-path calculation.

## 4. All momentum aliases and scale-independent free covariance

Use coarse momentum `k in [-pi,pi]^4`. Its `b^4` fine aliases are
`q=(k+2 pi l)/b`, with one complete set of residues `l` modulo `b` and principal
representatives for the fine momentum. Put

\[
 t_b(q_\nu)=\frac1b\sum_{r=0}^{b-1}e^{i r q_\nu},
 \qquad
 \widehat\Delta(q)=4\sum_{\nu=1}^4\sin^2(q_\nu/2).
 \tag{7}
\]

These are defined explicitly to include their values at vanishing numerator
and denominator. The scalar four-dimensional averaging factor is
`product_nu t_b(q_nu)`. The straight-path factor is `b t_b(q_mu)`. The closed
fine current lifted from `J` is still divergence free because

\[
 (e^{iq_\mu}-1)b t_b(q_\mu)=e^{ik_\mu}-1.
 \tag{8}
\]

It also has zero directional sums. On this complete closed current the
regulated Wilson Gaussian tends to the scalar multiplier
`1/hat Delta(q)` for every color. Parseval normalization gives the diagonal
coarse quadratic source coefficient

\[
 c_{b,\mu}(k)=\frac1{b^2}
 \sum_{l\in(\mathbb Z/b\mathbb Z)^4}
 \frac{|t_b(q_\mu)|^2\prod_{\nu=1}^4|t_b(q_\nu)|^2}
      {\widehat\Delta(q)}.
 \tag{9}
\]

It is tested only against closed, zero-period currents. The zero-mode term is
understood in the regulated full-field ratio just stated. Formula (9) keeps
every fine momentum alias and all edge/color components.

The exact finite Fourier identity
`sum_l |t_b((k+2 pi l)/b)|^2=1` follows by expanding the two finite sums and
using root-of-unity orthogonality. Also `|t_b|<=1` and
`hat Delta(k)<=b^2 hat Delta(q)`. Therefore

\[
 c_{b,\mu}(k)\le\frac1{\widehat\Delta(k)}.
 \tag{10}
\]

For the physical alias `q=k/b`, each of the four average factors and the
additional direction factor has modulus at least `2/pi`. Moreover
`hat Delta(k/b)<=|k|^2/b^2<=pi^2 hat Delta(k)/(4b^2)`. Keeping this one
nonnegative summand as a lower bound, while retaining all others in (9), gives

\[
 \boxed{\frac{(2/\pi)^{12}}{\widehat\Delta(k)}
 \le c_{b,\mu}(k)\le\frac1{\widehat\Delta(k)}}.
 \tag{11}
\]

The inequality is valid for every nonzero coarse momentum, every positive
integer `b`, every lattice volume with that block division, all four
orientations and all three colors. It removes the linear `b` covariance loss
of the old map in this new quadratic reference.

## 5. Actual repeated Gaussian composition and its added noise

The identity

\[
 t_{ab}(q)=t_a(bq)t_b(q)
 \tag{12}
\]

follows by uniquely writing every offset as `bs+r`. The straight-path factor
has the same composition law. Since the omitted connector terms in (6) are
coarse gradients and the map takes a fine gradient to its coarse-root
gradient, repeated derivatives compose on every closed current to (9) with
`b=3^j`. This is a calculation for the actually repeated new kernel, not an
assertion that repeated nonlinear compact path means equal a direct mean.

The covariance of an independent full-edge unit noise after a subsequent
`b`-block is, on closed currents, bounded by `b^{-2}`: remove the
`1/hat Delta(q)` factor in (9), and use the same finite Fourier identity.
At each new step the Gaussian kernel adds independent covariance
`kappa^{-1}`. All noises and all components are retained. For `j` repeated
steps their total contribution is bounded by

\[
 \frac1\kappa\sum_{s=0}^{j-1}3^{-2s}\,\mathbf1
 =\frac{9(1-9^{-j})}{8\kappa}\,\mathbf1
 \le\frac9{8\kappa}\,\mathbf1.
 \tag{13}
\]

Since `hat Delta(k)<=16`, the complete repeated free covariance on the stated
currents satisfies

\[
 \boxed{(2/\pi)^{12}\,\widehat\Delta(k)^{-1}
 \le \text{repeated covariance}
 \le(1+18/\kappa)\,\widehat\Delta(k)^{-1}}.
 \tag{14}
\]

The physical covariance includes the common factor `g^2`. If kernel noise
widths differ between steps, the exact sum uses those squared widths in (13);
no bound by a chosen running coupling is automatic.

## 6. Unfinished interfaces

This new map has a uniform all-depth free gauge covariance and an exact compact
full-source identity. C11 nevertheless remains open as a complete statement.
One must prove uniform local analytic bounds for the actual non-Abelian
reconstruction and kernel normalization, the full background-dependent
fermionic family, and the connected conditional integration norm. The
quadratic comparison (14) alone is not an exponential-locality theorem for
that conditional covariance. The new reference marginal relative to coarse
Haar is also not automatically one; its effect on the old C10 conditional norm
must be established or a compatible norm theorem proved explicitly.

The denominator in (1), the noise in (13), every intermediate gauge field in
(5), the compact complement and the physical determinant all remain present.
No milestone status follows from the free reference repair alone.

## 7. Verification and the next analytic input

The exact finite certificate in `averaged_block_certificate.json` verifies all
six coordinate planes on the full periodic six-site-per-direction lattice,
including connector cancellation, divergence, periods, all momentum aliases,
and equality with direct full-lattice Fourier sums. The averaged plaquette
variance per unit color and per `g^2` is exactly

\[\frac{370206691}{2579260320}.\]

It also verifies equality of two consecutive side-three derivatives with the
direct side-nine derivative on the full eighteen-site-per-direction lattice.
The zero-mode numerator is exactly zero for the specified observable; all
three gauge color copies remain present. These are finite checks only.

`averaged_free_locality.md` proves the separate arbitrary-depth holomorphic
kinetic family and the next complete conditional gauge covariance gap and
exponential locality. The normalization proof in the sibling
`kernel_normalization` directory controls the exact nonlinear kernel remainder.
