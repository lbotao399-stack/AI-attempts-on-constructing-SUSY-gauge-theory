# An explicit volume-rate lower bound for the original signed partition

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`.
27 November 2026, America/Los_Angeles. Original Wilson–Majorana route,
Issue 149, task `cliff40-15`, PR 166. Input
`47c86c54fef029f2fd68d024d02c39a605bd7459`.

**Actual-model quantitative bound; no tuned-mass existence or new credit.**
Work at theta zero and in the original unfluxed center background.
The original antiperiodic Majorana field, all four spinor outputs, every
gauge link, temporal holonomy and signed Pfaffian remain. There is no
assumption of a physical Dirac inverse or a physical spectral gap.

`/root/tuning_rg` identified the stronger already proved mass-comparison
supplier (1); `/root/tuning_scope` suggested the simpler rational floor
below. Those contributions are disclosed. Distinct whole-proof review
checks both corollaries and the original normalization.

The imported [mass comparison](../inputs/wilson_mass_normalization.md)
already proves, in precisely the original canonical normalization,

\[
Z_m\ge(1+m)^{6V}Z_{\rm gauge},\qquad m>-1,
\tag{1}
\]

where the existing notation \(V\) is the full number of lattice sites
and \(Z_{\rm gauge}\) is the integral of the original Wilson gauge
weight over all original links, with no fermion factor. Its positivity
is used only after the complete physical transfer comparison (1).
Restricting the original signed many-time Pfaffian integral to a selected
region would not prove (1) and is not used.

## 1. Exact theorem

For the same finite thermal lattices as (1), \(\beta\ge1\), and
\(m>-1\),

\[
\boxed{
Z_m\ge
\left[\frac{(1+m)^6}{576^4e^3\beta^6}\right]^V>0.
}
\tag{2}
\]

For the original four-dimensional periodic size \(N\), \(V=N^4\).
In particular, throughout the entire independent conditioning rectangle,

\[
3\mid N,\quad N\ge36,\quad |m|\le1/2592,
\quad 4\le\beta\le4N,
\]

the following explicit positive **rational** number is a valid lower bound:

\[
\boxed{
Z_N(m,\beta)>
\left[
\frac{2591^6}
 {27\cdot2592^6\cdot576^4\cdot(4N)^6}
\right]^{N^4}.
}
\tag{3}
\]

This replaces a search for a positive partition margin by a closed rational
expression with a sharper volume rate than the older explicit floor.
It is not the first proof that an explicit partition floor exists.
The separate search for a positive full-current Wronskian
margin is still needed; (2)–(3) do not provide it or a Ward root.

A simpler, weaker rational bound on that same whole rectangle is

\[
\boxed{Z_N(m,\beta)>\left(\frac1{2^{63}N^6}\right)^{N^4}.}
\tag{3a}
\]

Indeed, \(1+m>1/2\), \(576<2^{10}\), \(e^3<2^5\), and
\(\beta^6\le2^{12}N^6\); the six numerator powers cost \(2^6\),
and \(6+40+5+12=63\). At the first admitted cutoff this gives

\[
\boxed{
Z_{36}(m,\beta)>
\frac1{2^{125971200}3^{20155392}},
\quad |m|\le1/2592,\quad 4\le\beta\le144.
}
\tag{3b}
\]

Here \(36^4=1679616\) and \(36^6=2^{12}3^{12}\), so the exponents
are \((63+12)1679616=125971200\) and
\(12\cdot1679616=20155392\). This is an analytic bound for the full
physical integral, not an evaluation of that integral.

## 2. Normalized Haar volume without discarding any gauge variable

For a single \(SU(2)\) link, its angle from the identity is
\(\arccos(\operatorname{tr}_{\mathbf2}U/2)\), between zero and pi.
The normalized Haar measure of the angle ball of radius \(r\),
\(0<r\le1\), is exactly

\[
\frac2\pi\int_0^r\sin^2 s\,ds.
\tag{4}
\]

For \(0\le s\le1\), the elementary integral form of Taylor's theorem
gives

\[
\sin s\ge s-\frac{s^3}{6}\ge\frac56s.
\]

Since \(\pi<4\), equation (4) is bounded below by

\[
\frac{25}{54\pi}r^3
>\frac{25}{216}r^3
>\frac{r^3}{9}.
\tag{5}
\]

These are normalized Haar volumes, not Lebesgue volumes in an unnormalized
link chart. There is no gauge fixing. All original links are integrated
independently in the positive integral in (1).

## 3. All links and all plaquettes

In \(Z_{\rm gauge}\), restrict every one of the \(4V\) original links
to angle at most \(1/(4\sqrt\beta)\). This radius is at most one for
\(\beta\ge1\). The original Wilson plaquette is an ordered product of
four link factors, with inverses when prescribed. The angle is the
bi-invariant distance on the unit three-sphere representation of
\(SU(2)\); inversion preserves it, and the triangle inequality gives

\[
\arccos\frac{\operatorname{tr}_{\mathbf2}U_p}{2}
\le\frac1{\sqrt\beta}.
\tag{6}
\]

No commutativity of the four link factors is assumed. The bound
\(1-\cos s\le s^2/2\) and (6) give, for each of the original
\(6V\) plaquettes,

\[
\beta\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
\le\frac12.
\tag{7}
\]

The complete Wilson weight in that region is therefore at least
\(e^{-3V}\). Each link's normalized Haar volume, by (5), is at least

\[
\frac1{9}\left(\frac1{4\sqrt\beta}\right)^3
=\frac1{576\beta^{3/2}}.
\tag{8}
\]

Multiplying every independent link integral, and retaining every plaquette,
proves

\[
\begin{aligned}
Z_{\rm gauge}
&\ge e^{-3V}
       \left(\frac1{576\beta^{3/2}}\right)^{4V}\\
&=\left[\frac1{576^4e^3\beta^6}\right]^V.
\end{aligned}
\tag{9}
\]

All other gauge regions remain in the original positive integral. Keeping
one region in a lower bound does not replace that integral by a restricted
law. Combining the exact signed comparison (1) with (9) proves (2).

For (3), substitute \(1+m\ge2591/2592\) and \(\beta\le4N\) into
(2), then use the strict elementary bound \(e<3\). The result contains
only integers, positive rational powers with integer exponent \(N^4\),
and the supplied cutoff. No unknown compact minimum occurs.

## 4. Exact improvement over the earlier absolute lower bound

The older [thermal endpoint theorem](../inputs/thermal_mass_endpoint.md)
supplies \(e^{-12\beta V}(1+m)^{6V}\). The ratio of the new lower bound
to that earlier lower bound is exactly

\[
\left[\frac{e^{12\beta-3}}{576^4\beta^6}\right]^V.
\tag{10}
\]

For every \(\beta\ge4\), this is greater than \(e^{8V}\). Indeed,
\(e>8/3\) follows from the first four terms of its positive series,
and gives \(\log576<7\) and \(\log4<3/2\). Consequently

\[
48-3-4\log576-6\log4>48-3-28-9=8.
\]

The derivative of \(12\beta-3-4\log576-6\log\beta\) is
\(12-6/\beta\ge21/2\) on this range. More explicitly,

\[
\log\frac{\text{new lower bound}}{\text{earlier lower bound}}
>V\left[8+\frac{21}{2}(\beta-4)\right].
\tag{11}
\]

At the prescribed coupling with the existing fixed positive constant
\(K_0\), substitute \(\beta_N=4\log N/K_0\) into (2):

\[
\boxed{
Z_N(m,\beta_N)\ge
\left[
\frac{(1+m)^6K_0^6}
 {576^4e^3\,4^6(\log N)^6}
\right]^{N^4}.
}
\tag{12}
\]

Equivalently, the exact logarithmic lower bound per original site is

\[
\frac{\log Z_N(m,\beta_N)}{N^4}
\ge6\log(1+m)+6\log K_0-4\log576-3
   -6\log4-6\log\log N.
\tag{13}
\]

For every fixed \(K_0>0\), these statements apply once \(\beta_N\ge1\).
The independently checked conditioning-domain admission for fixed
rational \(K_0\) is recorded in
[the strategy audit](../scope/fixed_coupling_tuning_strategy.md).

## 5. Certification scope and unchanged physical gap

Equation (3) is an explicit whole-domain denominator margin for complete
raw-integral certification. For a rational upper enclosure of beta,
substituting that upper endpoint in the rational version of (2) also
gives a pointwise certified margin. No numerical estimate of a signed
partition is treated as an exact lower bound.

The imported mass-normalization theorem already cancels \(Z_{\rm gauge}\)
from its complete normalized source and mass-response bounds. We do not
claim those earlier coupling-independent estimates as new consequences
of (2), or claim that this absolute denominator floor improves them.
It also does not turn the signed physical gauge functional into a
positive classical probability measure.

The full-current determinant, the original Ward numerator and their
relative signs remain distinct. None of (2)–(13) proves a negative value
of the previously published scalar tuning certificate, an actual critical
mass, a compatible interacting trajectory or critical source locality.
The completed C08 and B08.2.2.2 gates are not counted again. Additional
credit remains zero; the accepted score is `202/5 = 40.40`.

The method uses the same elementary small-link-volume idea as earlier
native-regulator lower bounds, with the original signed Wilson thermal
comparison (1) providing the necessary regulator-specific input. No
claim of a new general Haar-volume principle is made.
