# Complete temporal source padding and an original-current derivative bound

2 December 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra
Pro, `/root/temporal_intertwiner`. Task `cliff40-16`, Issue 150.

This calculation concerns the original complete source, with all four
spinor outputs and both thermal arcs. It proves an inward-transport bound
for the complete centered temporal derivative relative to the original
propagated current. It also identifies exactly how the complete native
heavy residual is padded and reflected. It does not bound its electric
minus magnetic term relative to the original full current, and it does
not establish the interacting Ward numerator sign.

## 1. Source conventions and the exact temporal padding

Use the original positive canonical transfer `T`, complete two-step source
`T_(chi_a)`, and `chi=chi^E+chi^B`. The output index `a` takes all four
spinor positions. The exact graded coherent map, including the full
density and coincident contacts, is source equations (4), (8), (9) and
(22) in [source]. The complete norm is source equation (4) in [energy].
The mass-domain extension and real source-plane adjunction are [plane].

Use the published transfer-word order in [ward], equations (12) and
(17). In a common window from time `-2` through time `2`, the source
centered at `1` occupies `[0,2]` and the source centered at `-1` occupies
`[-2,0]`. In that original order coefficientwise multiplication of the
exact coherent kernels gives the following **span-four** marks:

\[
\begin{aligned}
T_{\chi_a(1)}^{(4)}&=T^2T_{\chi_a},\\
T_{\chi_a(-1)}^{(4)}&=T_{\chi_a}T^2,\\
T_{\chi_a(0)}^{(4)}&=TT_{\chi_a}T,\\
T_{\partial_0^c\chi_a}^{(4)}
&=\frac12\left(T^2T_{\chi_a}-T_{\chi_a}T^2\right).
\end{aligned}
\tag{1}
\]

The superscript `(4)` records the common four-step window; it is not a
different physical source. Every factor in (1) is a positive power of
the original transfer. Neither an inverse of a physical matrix nor an
inverse transfer norm is used. In particular, moving only the gluino
inside its curvature coefficient is not the operation in (1).

The orientation in (1) can be checked without an adjoint convention. In
an ordered trace against an unchanged two-step source, the surrounding
powers are `t-3` and `N-t-3`. Inserting the last line gives

\[
\begin{aligned}
&\operatorname{Tr}\left(
T_{\partial_0^c\chi_a}^{(4)}T^{N-t-3}
T_{\chi_b}T^{t-3}\right)\\
&\quad=\frac12\operatorname{Tr}\left(
T_{\chi_a}T^{N-t-3}T_{\chi_b}T^{t-1}
-T_{\chi_a}T^{N-t-1}T_{\chi_b}T^{t-3}\right).
\end{aligned}
\tag{2}
\]

These are precisely the original separations `t+1` and `t-1`, in the
source theorem's ordering. Its common odd-source minus sign remains
the same for both terms. The original antiperiodic
continuation is unchanged. At the clocks used below the two source
windows are separated, and the retained holonomy and ordinary Fock
trace supply the same thermal seam as in [source].

## 2. The complete native heavy residual

At `m=-1/2`, [native], equation (8), is an equality of full original
Grassmann polynomials. Subtract its exact heavy term. The electric
Clifford coefficient anticommutes with `gamma_0`, and the magnetic
coefficient commutes with it. Consequently

\[
\begin{aligned}
\partial_0^c\chi-\frac34\gamma_0(\chi^B-\chi^E)
={}&\sum_a\gamma(F^a)
\left(\nabla_0^c-\frac34\gamma_0\right)\lambda^a\\
&+\frac12\sum_a\left[
\gamma((T_0F-F)^a)(T_0\lambda)^a
-\gamma((T_0^\dagger F-F)^a)(T_0^\dagger\lambda)^a
\right].
\end{aligned}
\tag{3}
\]

The existing color label on the right is summed, whereas the spinor
output on the left remains open. Equation (3) retains every temporal
curvature difference and every clover leaf. Applying the *linear full
source map to (3)* gives the exact span-four mark

\[
\boxed{
T_{\partial_0^c\chi-\frac34\gamma_0(\chi^B-\chi^E)}^{(4)}
=\frac12(T^2T_\chi-T_\chi T^2)
-\frac34\gamma_0T T_{\chi^B-\chi^E}T.}
\tag{4}
\]

This is an operator identity before taking a thermal trace, not merely
an equality of one selected correlator. The canonical map in [source]
maps the complete polynomial before multiplication of coincident
operators. Thus all internal density derivatives and the higher Fock
components present when the electric clover is written using its
ordered Haar derivatives remain inside the complete marks in (4).

To replace the first term on the right of (3) by its spatial Wilson row,
one may additionally use the entire two-source cofactor identity
[native], equation (6). For the two separated original sources its
contact term is zero by its stated temporal support. For further source
rows every Berezin contact remains exactly as in the original Ward
identity, equation (13). This cofactor replacement is an identity of
the relevant source coefficients; it is not needed to prove (4).

The point-split cubic action-variation term in the original Ward
identity, equation (19), is a further physical insertion. Equation (4)
does not identify that separate term with the native heavy residual or
discard it. Nor does (4) permit replacing any individual differentiated
density mark by the whole current.

## 3. Reflection of the complete derivative and residual

In the original Weyl convention, every real complete current in the
electric-magnetic source plane satisfies

\[
T_{\Phi_a}^{\dagger}
=\sum_b(-C\gamma_0)_{ab}T_{\Phi_b}.
\tag{5}
\]

The original matrix `-C gamma_0` is real and unitary in this convention;
`gamma_0` is real and anticommutes with it. Taking the adjoint of the
last line of (1) reverses the two ordered products. Therefore

\[
\left(T_{\partial_0^c\chi_a}^{(4)}\right)^\dagger
=-\sum_b(-C\gamma_0)_{ab}
T_{\partial_0^c\chi_b}^{(4)}.
\tag{6}
\]

The same rule holds for the other complete term in (4):

\[
\left[\gamma_0TT_{\chi^B-\chi^E}T\right]_a^\dagger
=-\sum_b(-C\gamma_0)_{ab}
\left[\gamma_0TT_{\chi^B-\chi^E}T\right]_b.
\tag{7}
\]

Hence the **sum** in (4), with its cross terms intact, has this same
unitary adjunction. For any such complete mark, summing all four output
squares makes its joint transfer spectral weight symmetric under
interchanging the two energy labels. For `t=N/3`, its two-arc squared
norm consequently decreases under the change

\[
(t-4,N-t-4)\longmapsto(t-4+2k,N-t-4-2k),
\qquad0\le k\le N/6.
\tag{8}
\]

Indeed each interchanged spectral pair changes its factor
`cosh((N-2t)(E_r-E_s)/2)` into
`cosh((N-2t-4k)(E_r-E_s)/2)`, whose argument has no larger absolute
value. Here `E_r=-log(lambda_r/||T||_kin)` are the original nonnegative
transfer energies; the common normalization cancels from their
difference. This proves inward contractivity of the complete native
heavy residual in its own original two-arc norm. It does not provide
an initial bound for that norm relative to the full current.

## 4. A derivative bound in the original full-current normalization

Write the existing full-current norm as `N^3 Z_N c_2(s)` at a separation
`s`, with the same original canonical normalization. All powers below
are positive at the asserted clocks. Expanding the two ordered terms
in (1), with their cross term, gives the exact equality

\[
\begin{aligned}
&\sum_a\left\|
T^{(s-4)/2}T_{\partial_0^c\chi_a}^{(4)}
T^{(N-s-4)/2}\right\|_2^2\\
&\qquad=\frac{N^3Z_N}{4}
\left[c_2(s-2)+c_2(s+2)-2c_2(s)\right].
\end{aligned}
\tag{9}
\]

This is a centered **second** difference in the original positive
current reading. No absolute-background cofactor has replaced it.
Its spectral coefficient relative to that same current is
`sinh^2(E_r-E_s)`. Let `t=N/3` and take an integer
`1<=k<=N/12`, so `s=t+2k<=N/2`. The symmetric spectral pairs from (5)
give, term by term,

\[
\begin{aligned}
&\frac{\cosh((N-2t-4k)(E_r-E_s)/2)}
{\cosh((N-2t)(E_r-E_s)/2)}
\sinh^2(E_r-E_s)\\
&\qquad\le 2e^{-2k|E_r-E_s|}\sinh^2(|E_r-E_s|).
\end{aligned}
\tag{10}
\]

For `k=1` the right side is
`(1-e^(-2|E_r-E_s|))^2/2<=1/2`. For `k>1` its maximum over a
nonnegative energy difference occurs at
`coth(|E_r-E_s|)=k`, giving exactly

\[
\boxed{
\frac{\displaystyle\sum_a\left\|
T^{(t+2k-4)/2}T_{\partial_0^c\chi_a}^{(4)}
T^{(N-t-2k-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
\le\frac{2}{k^2-1}
\left(\frac{k-1}{k+1}\right)^k,\qquad1<k\le N/12.}
\tag{11}
\]

For every admitted `N>=36`, the integer choice `k=floor(N/12)>=3`
is allowed. The maximand in (10) decreases with `k` at every
nonnegative energy difference. Its value at `k=3` is `1/32`. Thus

\[
\frac{\displaystyle\sum_a\left\|
T^{(t+2\lfloor N/12\rfloor-4)/2}
T_{\partial_0^c\chi_a}^{(4)}
T^{(N-t-2\lfloor N/12\rfloor-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\le\frac1{32}.
\tag{12}
\]

This bound uses the actual original transfer and full current and is
valid in particular at `m=-1/2`, `beta=4 log N`. It does not use an
extensive energy bound, an inverse-arc operator norm or a new source
denominator. Keeping the exact right side of (11) gives a quantity
tending to zero with the chosen `k`.

The numerator in (11) is at the inward separation `t+2k`. This does
not bound the derivative norm at the unshifted Ward separation `t`:
at `k=0` the scalar factor is `sinh^2(E_r-E_s)` with no uniform
upper bound. A physical fixed-`t` application must provide an exact
placement that uses the inward column without a compensating outward
transport of its other factors. Equation (11) alone does not provide
that placement.

## 5. The remaining mixed-plane comparison

The second term of (4), with the same separation `s`, has squared norm

\[
\frac9{16}\sum_a
\left\|T^{(s-2)/2}T_{(\chi^B-\chi^E)_a}
T^{(N-s-2)/2}\right\|_2^2.
\tag{13}
\]

Its real source-plane adjunction gives inward contractivity, but its
denominator is initially the `chi^B-chi^E` current. The available
source-plane coercivity does not give a uniform upper comparison of
(13) with `N^3 Z_N c_2(t)`, where the original full current is
`chi^B+chi^E`. The mixed term between (13) and (9) must likewise be
retained. Equations (9)–(12) prove one complete component of the desired
original-current-relative transport. Equations (4), (6)–(8) prove that
the complete native residual preserves its own bound under inward
transport. The remaining electric-magnetic comparison and the full
Ward source terms are not completed by these identities. No score
change is requested.

## Exact algebra verification

`python -I -B verify_complete_temporal_source_padding.py` passes 471
exact assertions. It uses two complete four-state parity-even positive
transfer fixtures, including a non-diagonal transfer, and retains all
four source rows with linear and cubic odd terms. Independent ordered
trace and norm expansions verify the future-minus-past orientation,
the complete residual adjunction, both thermal arcs, (9), and the
original-current bound at `N=36,39,48`. Rational scalar calculations
check the maximizing coefficient. These are finite operator-algebra
checks, not an interacting Wilson gauge integral or a substitute for
the general spectral proof. The adjacent receipt records their scope.
The final replay also used `--source-cache source_cache`, separately
rehashing all eight immutable inputs against the Git blobs, byte counts
and SHA-256 digests in `complete_temporal_transport_sources.json`.
Without that option the verifier explicitly records that no source-byte
audit was run.

## Immutable sources

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md
[energy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/complete_current_transport_limit.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[native]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/native_heavy_spin_residual.md
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_defect/strictness/full_ward_defect_adjoint.md

The corresponding Git blobs are respectively
`75324f1cb1179284b54652d2eb2dc8f16e2087a5`,
`3df23392760934406eace2455ef9a9f364cc95c5`,
`2a8f3caa952f006a14ecb0e413dc485b4f856846`, and
`077fc4d3bf04a1b9ab7bdcd376d2a9c358a4ad36`.
The additional full Ward strip source [ward] has blob
`fe4608211f6a5f446ec334451e326bb1cb7d63e3`.
