# Complex links, reference mass, and spatial decay on the intrinsic domain

25 November 2026. Human operator: Li Botao (`lbotao399-stack`).
AI author: ChatGPT GPT-6 Astra Pro, coordinating agent `/root`.
Issue #92. Input `8316bf4e302d1e3c734f433907e174c983628666`.
A separate AI mathematical review is required.

This note uses the exact operator, domain and constants of
[intrinsic_linear_covariance.md](intrinsic_linear_covariance.md).
The notation `sigma`, `S_1`, `L=3^k`, `kappa_L=2/(L-1)`,
`Q_history` and `A` is unchanged. In formulas we retain its
`\mathcal A`. The new parameter `m` is an **additive current reference
mass**, so the matrix below is `mathcal A+m I`. At a later blocking
depth this is not identified with the microscopic bare mass or with the
full interacting mass coordinate.

## 1. Complete complex-link perturbation

At every actual link of every level use the same relative Pauli
exponential coordinates as the inherited curved-reference theorem.
Each of its three complex components has absolute value at most `rho`.
An adjoint word of `ell` actual links has the established complete
majorant `exp(3 rho ell)`. For complex coordinates the superscript
`dagger` on the forest maps denotes analytic continuation of the real
formula, with reverse transports replaced by group inverses. It does
not conjugate the coordinate arguments.

The starting Dirac word of displacement `r` has length `|r|_1`.
If `3 rho<=sigma/2`, its full row and column perturbation sums obey

\[
\begin{split}
&4\sum_{r\in\mathbb Z^4}e^{-\sigma|r|_1}
             (e^{3\rho|r|_1}-1)\\
&\qquad\le12\rho\sum_{r\in\mathbb Z^4}|r|_1
                         e^{-(\sigma-3\rho)|r|_1}
\le12\rho S_1(e^{-\sigma/2}).
\end{split}                                                     \tag{1}
\]

The first inequality uses
`exp(t)-1=integral_0^t exp(s) ds<=t exp(t)`, separately for every
word. All twenty-four paths and all winding displacements remain.

One entry of the actual composed forest has at most `8k` actual
links, counting each intermediate-level edge once. A Gram entry
therefore has at most `16k` such links. Its real scalar coefficient
is `L^{-4}`, and there are `L^4` entries in a full cell row or
column. If `48k rho<=1/2`, the complete Gram perturbation is bounded
by

\[
\begin{split}
\kappa_L(e^{48k\rho}-1)
&\le96\kappa_Lk\rho
=\frac{192k}{L-1}\rho
\le96\rho .
\end{split}                                                     \tag{2}
\]

Here `exp(t)-1<=2t` on `[0,1/2]` follows from
`exp(t)<=1/(1-t)`. The last inequality uses the exact integer bound
`2k<=3^k-1`, proved by induction starting with equality at `k=1`.
Equations (1)--(2) and the full block Schur inequality give

\[
\|\mathcal A(U_{\rm complex})-\mathcal A(U)\|
\le\rho[12S_1(e^{-\sigma/2})+96].                               \tag{3}
\]

This is an operator bound for the complete complex matrix; the sum is
not restricted to a fermion sector or a set of short words.

## 2. A simultaneous complex-mass and link domain

Choose

\[
0<\rho\le\min\left\{
\frac{\sigma}{12},\ \frac1{96k},\
\frac1{2616L[12S_1(e^{-\sigma/2})+96]}\right\},
\qquad |m|\le\frac1{2616L}.                                    \tag{4}
\]

The real intrinsic inverse theorem gives `||A(U)^{-1}||<=654L`.
The two perturbations in (3)--(4) satisfy

\[
\|\mathcal A(U)^{-1}\|
  \bigl(\|\mathcal A(U_{\rm complex})-\mathcal A(U)\|+|m|\bigr)
\le654L\left(\frac1{2616L}+\frac1{2616L}\right)=\frac12.
                                                                    \tag{5}
\]

The full Neumann series is consequently convergent, and

\[
\boxed{\quad
\|(\mathcal A(U_{\rm complex})+mI)^{-1}\|\le1308L .
\quad}                                                            \tag{6}
\]

The inverse is holomorphic on the interior of (4), with a continuous
extension and the same bound on its closed domain. The charge form
`C` and the analytic reverse-path convention are unchanged, so the
conditional skew matrix is `C(A+mI)`. Its Pfaffian is nonzero on
this domain. Its full factor and all original-source contacts remain
in Gaussian completion. This assertion concerns the **lifted
conditional Pfaffian**, not the physical unlifted Pfaffian.

At real links alone, the wider reference interval
`|m|<=1/(1308L)` also gives (6), by the same calculation with no
link perturbation. Neither interval is asserted to contain the
unknown interacting critical trajectory.

## 3. Exponential inverse decay with the complete range retained

The Dirac kernel in (4) is bounded by
`4 exp(-3 sigma |r|_1/4)`. The Gram kernel has row and column
coefficient sum at most `exp(48k rho)<=2`, and its endpoint
displacement is at most `4(L-1)`.

Let `vartheta` be positive and obey

\[
\vartheta\le\min\left\{
\frac\sigma4,\ \frac1{8(L-1)},\
\frac1{2616L[4S_1(e^{-\sigma/2})+32]}\right\}.                   \tag{7}
\]

Conjugate the complete finite operator by an exponential distance
weight about any chosen site. The diagonal mass commutes with the
weight. The Dirac part changes in row and column sums by at most

\[
4\sum_r e^{-3\sigma|r|_1/4}(e^{\vartheta|r|_1}-1)
\le4\vartheta S_1(e^{-\sigma/2}).                               \tag{8}
\]

For the Gram part, (7) gives `vartheta |x-y|_1<=1/2` within
each cell. Its complete change is at most

\[
\kappa_L\,2\,2\vartheta\,4(L-1)=32\vartheta .                  \tag{9}
\]

The inverse in (6) times the sum of (8)--(9) is at most one half.
A second exact Neumann inversion proves

\[
\boxed{\quad
\|(\mathcal A(U_{\rm complex})+mI)^{-1}(x,y)\|
\le2616L\,e^{-\vartheta\operatorname{dist}(x,y)} .
\quad}                                                           \tag{10}
\]

The distance is the original fine-site torus distance. In the
periodized Dirac sum its variation is bounded by the length of each
cover displacement. Thus (8) sums every winding and preserves the
thermal sign; it adds no volume factor. The bound is on the full
spinor/color block.

## 4. Complete original-source consequence at a fixed complex background

The complex composed forest and its analytic reverse obey

\[
\|Q_{\rm history}\|,\ \|Q_{\rm history}^{\dagger}\|
\le e^{24k\rho}\le e^{1/4}\le\frac43 .                         \tag{11}
\]

For example its row coefficient sum is at most `L^2 exp(24k rho)`
and its column sum at most `L^{-2} exp(24k rho)`; their geometric
mean gives (11). Therefore the unchanged exact mean satisfies

\[
\left\|\frac{2\sqrt L}{L-1}
       (\mathcal A+mI)^{-1}Q_{\rm history}^{\dagger}\right\|
\le\frac{2L}{L-1}\,1308\,\frac43\sqrt L
\le5232\sqrt L .                                                \tag{12}
\]

Use precisely the original-row convention of
`stage45_20261124/sources/grouped_covariance_and_original_sources.md`,
equations (14)--(16). Thus `R=aL`, the original row bound is
`||F_i(a)||_2<=sqrt(a) u_i`, its source radius is `rho_i`, and
`U_source=sum_i rho_i u_i`. The terminal fermion radius `h` is the
existing C10 projective exterior radius. For rows satisfying that
bound at the chosen complex background, the complete source
polynomial has the C10 bound

\[
\boxed{\quad
\exp\left[5232h\sqrt R\,U_{\rm source}
                 +654R\,U_{\rm source}^{\,2}\right].
\quad}                                                           \tag{13}
\]

The coefficients follow explicitly from
`5232 sqrt(L) sqrt(a)=5232 sqrt(R)` and
`(1308L/2)(sqrt(a) U_source)^2=654R U_source^2`.
The displayed bound applies only to the complete source exponential.
The conditional Pfaffian and scalar kernel normalization remain as
exact separate factors of the full Gaussian identity; they have not
been bounded or divided out by (13). All remaining interactions also
remain inside their exact conditional expectation. This is not a
theorem for the stronger canonical local coefficient norm at the same
radius.

## 5. Exact limits of this extension

Equations (6) and (10) give a complex operator neighborhood and
spatial matrix-entry decay. They do not by themselves give the
complete rooted sum of **background Taylor coefficients** needed
by the local interacting integration theorem. A supremum on a
polydisc cannot be substituted for that stronger coefficient sum.
Gauge-dependent source rows must retain their full background
dependence under subsequent integration.

All estimates are conditional on the real intrinsic history domain
of the companion theorem. They do not estimate its complementary
weight, the interacting scalar output, signed physical partition
ratios, critical tuning or nonlinear contraction. At later free
depth the exact opposite reference change remains in the
interaction. No C14/C15 completion or new score is claimed.
