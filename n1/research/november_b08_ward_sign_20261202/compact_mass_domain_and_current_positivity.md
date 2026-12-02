# Actual current positivity and the mass domain of the compact comparison

2 December 2026, America/Los_Angeles. Human operator: Li Botao.
Derivation and independent source-domain review: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/mass_bracket`. This is a separate internal AI
contribution under Issue #150, `cliff40-16`, Wilson–Majorana B08.3.3.
It is not external human refereeing or a proof-kernel verification.
The current main instructions were inspected at
`3e6e980e15db69fdbd3c2ebe2d620229217efa3a`.

The complete original compact gauge integral, signed Majorana orientation,
four-component sources, all clover leaves, original thermal seam and both
independent histories remain unchanged. The new mass under consideration
is `-1/2`; it is an auxiliary sign endpoint, not an assertion that the
original final critical-mass cap has changed.

## 1. Actual full-current row positivity holds throughout `m > -1`

The [full-current faithfulness proof][faithfulness] states its theorem on
the small mass cap. Each step of its proof in fact applies at every finite
real mass `m > -1`, as checked below. Consequently, for the original
physical clock and every finite positive coupling,

\[
\boxed{
3\mid N,\quad N\ge36,\quad m>-1,\quad \beta>0
\quad\Longrightarrow\quad
c_2(N/3)>|c_1(N/3)|.
}
\tag{1}
\]

In particular both original complete spin norms
`p_+ = (c_2+c_1)/2` and `p_- = (c_2-c_1)/2` are strictly positive
at `m=-1/2`, including `beta=4 log N`. They may be arbitrarily small
as the cutoff changes. Equation (1) supplies no mixed Ward determinant
margin or signed numerator bound.

Here are the mass-dependent hypotheses in that proof. The original
hopping parameter is

\[
\kappa=\frac1{2(m+4)},\qquad 0<\kappa<\frac16.
\]

The canonical spatial matrix is, in the notation of the
[signed transfer comparison and normalization theorem][normalization],

\[
B_m=(1+m)I+W_s\ge(1+m)I>0,
\qquad
W_s=\frac12\sum_{i=1}^3(T_i-I)^\dagger(T_i-I).
\tag{2}
\]

Equivalently the hopping-normalized matrix has lower bound
`1-6 kappa > 0`. The complete Fock density is a congruence of
`det B` times the full second quantization of the positive inverse
matrix, with the original positive canonical rescaling retained.
Its pairing exponential is invertible. Thus it is strictly positive at
every spatial gauge configuration. At each fixed cutoff and mass,
compactness makes this density and the square root `M_g` used in
Sections 2–3 of [the faithfulness proof][faithfulness] bounded with
bounded inverse. No numerical uniformity of those inverses is needed.

The complete coherent source map is still an isomorphism: every one of
its finite coherent-monomial coefficients is a nonzero power of
`sqrt(2 kappa)`, and multiplication by the full Grassmann exponential
is invertible. This retains all occupation degrees and contacts.
The exact two-step current kernel, including the derivative of the
gauge weight, the entire fermionic density and all source rows, is the
same kernel as equation (4) of that proof. Its algebra uses only
`beta > 0` and `kappa > 0`.

The Wilson gauge convolution has strictly positive character
coefficients at every finite `beta > 0`; it is therefore injective
on the full gauge Hilbert space and on its invariant physical
subspace. Its smoothing and adjoint properties are independent of
mass. Removing the two smoothing factors by injectivity, as in
Section 3 of the source, is consequently valid throughout (2).

Finally, the physical commutator witness in Section 4 of the source
is mass-independent. Its full spinor coefficient obeys

\[
\left(\frac{\gamma_0\gamma_1-\gamma_0\gamma_2}{2}\right)^\dagger
\left(\frac{\gamma_0\gamma_1-\gamma_0\gamma_2}{2}\right)
=\frac12 I_4.
\tag{3}
\]

The two noncommuting loop holonomies in that witness have only the
center as stabilizer, which acts trivially on the adjoint Fock space.
The original smooth physical test sections therefore still witness
nonvanishing of every full spinor row. Positivity of the nonzero
coherent-map factor and `2 v/beta` is unaffected by replacing the
small mass cap by (2).

The two thermal orientations in the full spectral representation
then give, with exactly the source's `a_j,b_j,E_j`,

\[
\begin{aligned}
c_1(t)&=\sum_j a_j\sinh((N/2-t)E_j),\\
c_2(t)&=\sum_j b_j\cosh((N/2-t)E_j),
\qquad b_j\ge|a_j|,
\end{aligned}
\]

and at least one `b_j` is positive. All physical transfer
eigenvalues are positive and the complete source traces converge at
the separated clocks. Hence

\[
c_2(t)-|c_1(t)|
\ge\sum_j b_j e^{-|N/2-t|E_j}>0.
\tag{4}
\]

This proves (1), including odd and even temporal periods, without a
weak-coupling limit. The full-current theorem and the positive transfer
construction are inherited; the contribution here is their explicit
mass-domain extension needed for the new auxiliary endpoint. No
previously credited supplier is awarded again.

## 2. A uniform gap on every flat holonomy sector near `m=-1/2`

The [compact Ward theorem][compact], Section 1, and the more detailed
[compact logarithmic expansion][logarithmic] were stated on the small
mass cap. Their gauge-action geometry does not depend on mass. Their
finite source and vacuum amplitudes are full Berezin polynomials in
mass, so they and any fixed finite number of derivatives are uniformly
smooth on any compact real mass interval, at fixed cutoff.

The remaining issue is the nonzero positive central Pfaffian required
for division by the leading vacuum coefficient. The following direct
calculation supplies this hypothesis on

\[
-\frac34\le m\le-\frac14.
\tag{5}
\]

At a flat unfluxed configuration, the four commuting holonomies may
be diagonalized together. Each adjoint color sector has the original
periodic spatial momenta and antiperiodic temporal momenta shifted by
its holonomy angles. Keep all those sectors. At every such real
four-momentum `k`, the full Wilson spin matrix obeys

\[
\begin{aligned}
D_W(m;k)^\dagger D_W(m;k)
&=\left[
 \left(m+\sum_\mu(1-\cos k_\mu)\right)^2
 +\sum_\mu\sin^2 k_\mu\right]I_4\\
&=\left[
 m^2+2(1+m)\sum_\mu(1-\cos k_\mu)
 +2\sum_{\mu<\nu}(1-\cos k_\mu)(1-\cos k_\nu)
 \right]I_4\\
&\ge\frac1{16}I_4.
\end{aligned}
\tag{6}
\]

The sums retain all four axes. The inequality holds for every real
momentum, so it also covers a charged sector whose shifted temporal
momentum is zero. It does not rely on a special holonomy sector.
At the exact mass `-1/2` the last lower bound improves to `I_4/4`.
In particular, uniformly over the complete flat set and (5),

\[
\|D_W(m)^{-1}\|\le4,\qquad
\|\partial_mD_W(m)^{-1}\|
=\|D_W(m)^{-2}\|\le16.
\tag{7}
\]

The central flat field has strictly positive oriented Pfaffian. To
check its sign, continue from positive mass to (5). At the central
field all possible zeros of the free symbol require every sine to
vanish and `m+sum(1-cos k)=0`. There is no such zero between `-3/4`
and positive mass: at `m=0` all four momenta would have to vanish,
which the unshifted antiperiodic temporal prescription forbids;
the next possible Wilson zero has mass at most `-2`.
This argument works for both temporal parities.

The full commuting-holonomy family is connected. For a negative mass
in (5), equation (6) forbids a zero along that family, so the same
positive orientation holds on every flat holonomy sector. The
flat-field Pfaffian has the explicit lower bound

\[
\operatorname{Pf}(CD_W(m))\ge4^{-6N^4}>0
\tag{8}
\]

in the inherited normalized orientation. At `m=-1/2`, the right side
may be replaced by `2^{-6N^4}`. These are flat-field statements used
only to check the Laplace input. The actual gauge integral continues
to include nonflat fields with either Pfaffian sign and kernel strata.

## 3. The compact source theorem extends in `C^1` on (5)

The required checks in the pinned compact proof are now explicit:

| Step in the pinned proof | Validity on (5) |
|---|---|
| Exact tree gauge and central/noncentral flat decomposition | Depends on the original gauge action only. |
| Positive normal gauge Hessian away from the centers | Independent of the mass; each fixed-cutoff chart is retained. |
| Central quartic cone and its logarithmic residue | Independent of the mass; every central chart is retained. |
| Vacuum and complete source Taylor coefficients and their mass derivatives | Finite polynomials on the compact link space and compact interval (5). |
| Smooth flat-source covariance and its mass derivative | The full inverse and derivative bounds (7). |
| Division by the leading signed-vacuum coefficient | Strict positivity from (8) and the positive geometric chart factors. |

More explicitly, with the exact notation of equation (5) of the
[logarithmic source][logarithmic],

\[
A_N(m)=\frac{\mathfrak l}{4(2N^4)^3}
 \sum_{\text{central charts}}J_0(0)p_m(0)
\ge
\frac{\mathfrak l\,4^{-6N^4}}{4(2N^4)^3}
 \sum_{\text{central charts}}J_0(0)>0.
\tag{9}
\]

All factors here have the meanings fixed in that source. The bound
does not assert a cutoff-uniform vacuum coefficient.

The dominated central normal integral and the integrable subtracted
noncentral flat integral therefore give the same compact limiting
source amplitudes as before, now uniformly with one mass derivative
on (5). Both the nonconstant Maxwell covariance and the central
commutator covariance survive. In particular the exact compact
zero-spatial-momentum covariance is `-2/N` in each electric plane
and `1/N` in each magnetic plane after the original color trace and
spatial sum, as in equation (4) of [the compact Ward source][compact].
It cannot be replaced by the periodic Maxwell constant-mode convention.

For any fixed `N`, a strictly negative determinant of the resulting
compact limiting two-row matrix consequently transfers to the original
compact signed gauge integral for all sufficiently large `beta` at
that `N`. Equation (1) already makes both actual row denominators
strictly positive at every finite positive `beta`; they are not an
extra hypothesis of this transfer.

## 4. The unresolved simultaneous-coupling estimate

The same mass-domain extension applies to the first correction in
[the logarithmic source][logarithmic]. In its notation, at each fixed
`N` and uniformly in (5),

\[
\lim_{\beta\to\infty}
 (\log\beta)\bigl(c_O(m,\beta)-c_O^0(m)\bigr)
=\frac{\mathcal F_{O,N}(m)}{A_N(m)}-
 \frac13c_O^{\rm h}(m),
\tag{10}
\]

including one mass derivative. Here `c_O` is the original normalized
amplitude divided by `g^2=4/beta`, as in the source. The finite part
`mathcal F` integrates the complete noncentral flat stratum, with its
vacuum subtraction inside the integral. Its sign is not supplied by
the positive coefficient (9).

For a derivative-row source `R` and a positive full-norm row source
`Q`, the same exact finite-dimensional quotient calculation gives

\[
\begin{aligned}
\lim_{\beta\to\infty}(\log\beta)
\left(\frac{c_R}{c_Q}-\frac{c_R^0}{c_Q^0}\right)
={}&
\frac{\mathcal F_{R,N}/A_N-c_R^{\rm h}/3}{c_Q^0}\\
&-
\frac{c_R^0}{(c_Q^0)^2}
 \left(\frac{\mathcal F_{Q,N}}{A_N}-\frac{c_Q^{\rm h}}3\right).
\end{aligned}
\tag{11}
\]

This identifies the actual signed cancellation needed in a relative
current comparison. Neither the individual finite parts nor the
remainder after (10) were bounded uniformly in `N` by the source.
At the prescribed coupling, `log beta = log(4 log N)`; a fixed-cutoff
limit gives no bound for substitution at that moving value. The
exponentially small complete current amplitudes at the new massive
endpoint also require relative, rather than merely absolute,
control in (11).

Thus the justified actual-sign quantifier, once the compact negative
determinant is proved, is

\[
\forall N\ge36\text{ divisible by }3,\quad
\exists\,\beta_*(N)<\infty:\quad
\beta>\beta_*(N)\Longrightarrow P_N(-1/2,\beta)<0.
\tag{12}
\]

It does not imply `beta_*(N) < 4 log N`. For any finite set of
admitted periods one may take the minimum of the finitely many
positive thresholds for the common parameter `g_N^2 log N` and
obtain one sufficiently small positive common coupling on that
finite set. This does not bound an infinite-cutoff common parameter
or admit its prescribed value one.

The [November mass/current audit][november], in its section on the
remaining continuum check, likewise requires the original Wilson
remainder and its actual current normalization rather than an
independent rescaling of the fitted mass. Equations (10)–(11)
retain that requirement. No B08.3.3 completion or score increase is
claimed here.

## Source pins and review scope

The following exact files were fetched and inspected. The reviewed
claims above are analytic domain and source checks; no numerical
evaluation of the interacting Haar integral was performed.

| Source | Commit | Git blob |
|---|---|---|
| Full physical current faithfulness | `f93e673a00254e362fda297b2ba8ff8b993837d1` | `ee95a1b141c71ea87b3517a13e53c56088ebb60c` |
| Compact Ward root, Section 1 | `43e9be571916c970549ea327bff3f362dd98b2b1` | `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5` |
| Compact first logarithmic correction | `b3b30aa366f6eab57bb95daf1226164fc4b7686f` | `c94f99eb8bb25bc806d704b2d6ee29dbff319618` |
| Fixed-period compact sign continuation | `5d1780556db6877e8de47bc1bfd4e7d08b2d101c` | `3685dcf6dc4a67142e2020a03e584e81d3da3310` |
| November QCD mass/current audit | `9b2971888b9d525431bdb398ae2cb3ac33bf28e5` | `fb46c40a8b539c0feafbc8a2d1775696719f7e69` |

[faithfulness]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f93e673a00254e362fda297b2ba8ff8b993837d1/n1/research/cliff40_20261126/15/b08_running_domain/signal/full_physical_chi_faithfulness.md
[normalization]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md
[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md
[logarithmic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b3b30aa366f6eab57bb95daf1226164fc4b7686f/n1/research/stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md
[november]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/mass-current-normalization.md
