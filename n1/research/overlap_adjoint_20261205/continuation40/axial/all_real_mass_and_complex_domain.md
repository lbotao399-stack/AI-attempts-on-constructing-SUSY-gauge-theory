# The full real mass axis and a zero-free complex neighborhood of the massless point

Human operator: Li Botao (李博滔). Author: ChatGPT GPT-6 Astra Pro,
`/root/axial_index`. Date: 5 December 2026 (Asia/Shanghai). Task: Issue #305;
route: adjoint overlap. Input research revision:
`16b339afb085c1c1a8dfa6ca6f02ec49f55d221f`.

This is a consequence of the newly established all-field index theorem.
The original complete measure, field orientation, normalization and source
ordering are retained. No score is assigned by this note. In particular it
does not identify a physical soft mass with a local running coefficient.

## 1. Existing notation and exact spectral input

Use `D=overlap`, `D_m=D+m(1-D)`, `C`, `chir`, `Z_m`, and the ordinary
coefficient notation `[m^j]` from
[the spectral mass theorem](../../spectral_mass.md). The external binary
center cochain `B`, its periods `b_mu,nu`, and the index `nu` are exactly
those of [the all-field theorem](../../nonabelian_center_index.md).
In the complex-domain statements `z` is the complex value of the same mass
parameter; it is not an eigenvalue label there. All physical source factors
remain in their original rows `f_i(U)`.

The complete Pfaffian already has the polynomial factorization

\[
\operatorname{Pf}(CD_m)=
m^{\dim\ker D/2}
\prod_{\substack{\zeta\in\operatorname{spec}(D)\\\operatorname{Im}\zeta>0}}
\bigl[|\zeta|^2+(1-|\zeta|^2)m^2\bigr]^{\operatorname{mult}(\zeta)/2}.
\]

Every multiplicity is even. The two chiral kernel dimensions are even, and

\[
\dim\ker D/2-\nu/2=\dim\ker(D)_{\mathrm{chir}=-1}\in2\mathbb Z.
\]

The new all-field theorem therefore converts the formerly field-dependent
mass sign into the single external-background phase:

\[
\boxed{
\operatorname{Pf}(CD_{-m}(U))=
(-1)^{b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}}
\operatorname{Pf}(CD_m(U)).}
\tag{1}
\]

This is true on the entire closed collar, for every real or complex `m`.
Every factor with a nonreal eigenvalue is strictly positive at every
nonzero real mass. Thus there is no fluctuating Pfaffian sign on either
open half of the real mass axis at any fixed external center background.
The background phase in (1) is preserved, not absorbed into the measure.

## 2. Untwisted positivity and all real-mass source bounds

For `B=0` the index is divisible by four, the kernel dimension is divisible
by four, and the same original Pfaffian is an even polynomial with
nonnegative coefficients. More explicitly,

\[
\begin{aligned}
&[m^{2j+1}]\operatorname{Pf}(CD_m(U))=0,\\
&[m^{2j}]\operatorname{Pf}(CD_m(U))\ge0,\\
&\operatorname{Pf}(CD_m(U))>0\quad(m\in\mathbb R\setminus\{0\}),\\
&\operatorname{Pf}(CD_0(U))\ge0.
\end{aligned}
\]

Integrating the actual gauge weight gives

\[
Z_{-m}=Z_m\ge Z_0>0\qquad(m\in\mathbb R),
\tag{2}
\]

where strict positivity at zero is the original
[quantitative normalization theorem](../../quantitative_normalization.md).
No sector is removed to obtain (2).

The original normality and Ginsparg–Wilson circle imply
`D+D^dagger=2D^dagger D` and `0<=D^dagger D<=1`. Direct expansion gives,
for every real `m`,

\[
\begin{aligned}
D_m^\dagger D_m
&=D^\dagger D
 +m(D^\dagger+D-2D^\dagger D)
 +m^2(1-D^\dagger-D+D^\dagger D)\\
&=D^\dagger D+m^2(1-D^\dagger D),\\
\min(1,m^2)1&\le D_m^\dagger D_m\le\max(1,m^2)1.
\end{aligned}
\tag{3}
\]

For `m!=0` the full inverse therefore obeys
`||(CD_m)^(-1)||<=min(1,|m|)^(-1)`. Apply the already proved
[complex-row Pfaffian Gram inequality](../../pfaffian_gram_bound.md) at each
gauge field, and then use the nonnegative original normalized gauge law in
(2). For every bounded gauge spectator `O(U)` and every ordered full row
family,

\[
\boxed{
\left|\left\langle O(U)\prod_{i=1}^{2k}(f_i(U)\lambda)\right\rangle_m\right|
\le\|O\|_\infty\,\min(1,|m|)^{-k}
\prod_{i=1}^{2k}\sup_U\|f_i(U)\|_2.}
\tag{4}
\]

The rows can be complex, gauge dependent, repeated or coincident. Odd total
fermion degree remains zero. The Wick pairing factorial is absent. The
estimate includes every original coordinate and is volume independent at
fixed nonzero dimensionless mass and fixed full-row norms. Its pole at zero
is explicit.

For a nontrivial fixed `B` with nonempty positive-weight support, the same
bound holds for nonzero real masses with that background's actual
denominator: at negative mass the numerator's vacuum density and its
denominator have the same constant sign (1). This is an equality for the
original signed quotient, not a replacement of its denominator. If the
phase is minus one, the twisted massless vacuum vanishes and no normalized
massless quotient is asserted.

## 3. A zero-free complex mass disk at the actual massless point

In the untwisted theory coefficientwise integration gives

\[
Z_z=\sum_{j=0}^{3|\Lambda|}[m^{2j}]Z_m\,z^{2j},
\qquad [m^{2j}]Z_m\ge0,
\qquad\sum_j[m^{2j}]Z_m=Z_1.
\]

For `|z|<=1`, keeping every coefficient,

\[
\begin{aligned}
|Z_z-Z_0|
&\le\sum_{j=1}^{3|\Lambda|}[m^{2j}]Z_m\,|z|^{2j}\\
&\le |z|^2\sum_{j=1}^{3|\Lambda|}[m^{2j}]Z_m
=|z|^2(Z_1-Z_0).
\end{aligned}
\tag{5}
\]

It follows, without a generic-nonvanishing assumption, that

\[
\boxed{
|z|\le1,\quad |z|^2(Z_1-Z_0)\le Z_0/2
\quad\Longrightarrow\quad |Z_z|\ge Z_0/2>0.}
\tag{6}
\]

If `Z_1=Z_0`, every nonconstant coefficient vanishes and the polynomial is
constant, so there is no exceptional division case. For a directly explicit
disk use the existing `E` and `delta` of
[the full-density estimate](../../density_continuation_mass_endpoint.md):

\[
\begin{aligned}
\delta&=\min\{1/3840,\sin(\pi/N_0)/64\},\\
E&=(18-12/N_0)\log2+10\log24+18\log960+16
-12\log\delta-6\beta(1-1/(2\cdot960^2)),\\
Z_0&\ge e^{-E|\Lambda|},\qquad
Z_1\le e^{(6\beta-12)|\Lambda|}.
\end{aligned}
\]

Consequently

\[
\boxed{
|z|\le2^{-1/2}
\exp[-(E+6\beta-12)|\Lambda|/2]
\quad\Longrightarrow\quad |Z_z|\ge\tfrac12e^{-E|\Lambda|}.}
\tag{7}
\]

The exponent's expense is positive by its displayed expression; thus this
radius is below one. The quadratic, rather than linear, vacuum displacement
in (5) is the additional benefit of the all-field index theorem. The
extensive cutoff dependence is retained.

Every full source coefficient is a finite polynomial in `z` before this
division. On the disk (7), `||D_z||<=||D||+|z| ||1-D||<=2`. The existing
Gaussian exterior coefficient norm gives `5^(3|Lambda|)` for the complete
source vector. Thus its normalized vector is holomorphic on that disk and
has the explicit bound

\[
2\exp[(E+6\beta-12+3\log5)|\Lambda|].
\tag{8}
\]

This includes saturated coefficients and their exact source contacts; no
pointwise fermion inverse is used in (5)–(8).

## 4. The massless full-density endpoint is two-sided

For `-1<=m<=1`, (3) gives `||D_m||<=1`. The original derivative proof for
the entire source vector therefore applies on the whole interval:

\[
\sup_U\left\|\frac{d}{dm}\int d\lambda\,
e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}\right\|
\le6|\Lambda|\,2^{3|\Lambda|}.
\]

Integrate from zero to the chosen signed mass, multiply by the actual gauge
factor, and use `Z_m>=Z_0` from (2). The same unsquared denominator identity
as the original C08 proof yields its complete normalized-density bound with
`m` replaced by `|m|`:

\[
\sup_U\left\|
\frac{\prod_pW_\beta(U_p)\int d\lambda\,
e^{\lambda^TCD_m(U)\lambda/2+\eta^T\lambda}}{Z_m}
-\frac{\prod_pW_\beta(U_p)\int d\lambda\,
e^{\lambda^TCD_0(U)\lambda/2+\eta^T\lambda}}{Z_0}
\right\|
\le12|\Lambda|\,|m|\,
e^{2(E+6\beta-12+3\log2)|\Lambda|}.
\tag{9}
\]

It is a same-cutoff, all-source theorem; (9) does not turn its extensive
microscopic price into a physical-resolution massless bound.

## 5. Scientific boundary

The negative-mass sign issue is resolved for this specified overlap measure
by the all-field index theorem, including its known background phase.
It remains distinct from the Wilson–Majorana sign problem. Positive
Pfaffians do not prove joint reflection positivity.

The actual denominator has a controlled two-sided real domain and a
nonempty complex neighborhood of zero. A physical Ward-mass prescription
may need additional nonzero source determinants; (6) does not supply those
by itself. The local source charge theorem also does not invert a singular
contact-subtracted covariance. Identification with the scalar coefficient
of the complete C13 local output, critical physical source estimates and
the interacting trajectory remain unproved here. No B08, C14, C15 or
continuum completion is requested on the strength of these finite-domain
consequences alone.
