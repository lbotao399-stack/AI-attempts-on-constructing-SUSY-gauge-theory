# Signed opposite-cut residual bound from the propagated original current

2 December 2026. Task `cliff40-16`, Issue 150, PR292, Wilson--Majorana
B08.3.3. Human operator: Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/signed_pairing`. Scientific input is PR292
`cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a`; instruction main is
`496b64b7c802cf87e13431a8b22630ea45a352a2`.
The quantitative inward null-square comparison in Section 2 was supplied
by `/root/signed_slope_bridge`, extending this author's strict-positivity
calculation. Distinct internal AI review is recorded separately.

**Result.** The complete opposite-cut signed pairing admits a bound using
the propagated original current, a retained signed scalar center, and
the complete differentiated residual. It does not require positivity of
the original Ward matrix. Its two scalar subtractions are solved exactly
in the original unweighted derivative-current Gram. They leave the
original opposite-cut null refit invariant. The physical smallness of
the differentiated residual is still required.

The pairing identity and scalar null refit are inherited from
[the complete opposite-cut proof][opposite]. The strict original scalar
slope and current Wronskian are inherited from [the endpoint slope
proof][slope]. The inward signed null-square comparison is proved in the companion
note. New here are the six-step current duality and explicit signed
upper bound using
the propagated current and both complete derivative-current directions.

## 1. Original source and domains

Keep
\[
m=-\frac12,\qquad\beta=4\log N,\qquad
3\mid N,\quad N\ge36,\qquad t=N/3.
\tag{1}
\]
The original inner product, complete two-step marked current,
four-step centered derivative, gamma matrices, signed vacuum, and
reader functions retain their meanings in [opposite] and [slope].
All coefficients in
\[
G_+(t)I+(\partial_0^c c_1(t))\gamma_0
\tag{2}
\]
stay evaluated at the original `t`. We use the established actual bounds
\[
G_+(t)>0,\qquad c_2(t)>|c_1(t)|,\qquad
G_+(t)c_2(t)+(\partial_0^c c_1(t))c_1(t)>0.
\tag{3}
\]
No assumption `G_+(t)>|partial_0^c c_1(t)|` is made.

The source `Phi` below is any complete four-step source with the
centered-derivative domain. The application in Section 5 uses exactly
\[
\Phi=\partial_0^c\chi+rac34\gamma_0(\chi^E-\chi^B).
\tag{4}
\]
Every differentiated density, cubic connection, transported curvature,
spatial term and coherent contact in (4) remains in its representative.
The two independent histories in the Ward determinant remain independent.
The current normalization in every trace is the original `N^3 Z_N`.

For the opposite shifts use the inherited real `k`, with
\[
2|k|\le t-6.
\tag{5}
\]
This suffices for the six-step representatives below. The reader norm
cut is `t+2k`; the differentiated-source norm cut is `t-2k`. The original
Ward pairing remains at `t`. Integer cuts include half-integer `k`.

## 2. The companion inward current lower bound

The separately proved [inward current comparison][inward] gives, for
\(t\le s\le N/2\),
\[
\boxed{\begin{aligned}
&G_+(t)c_2(s)+(\partial_0^c c_1(t))c_1(s)\\
&\quad\ge
G_+(s)c_2(s)+(\partial_0^c c_1(s))c_1(s)
+c_2(N/2)G_+\bigl(N/2-(s-t)\bigr)>0.
\end{aligned}}
\tag{6}
\]
At `s=t` this is the exact original Wronskian equality. At `s=N/2`
it is also equality. If `s-t>=1`, its midpoint derivative version is
\[
\begin{aligned}
G_+(t)c_2(s)+(\partial_0^c c_1(t))c_1(s)
\ge{}&G_+(s)c_2(s)+(\partial_0^c c_1(s))c_1(s)\\
&+(s-t)c_2(N/2)\|\partial_0^c\chi\|_{N/2}^2.
\end{aligned}
\tag{7}
\]
These are complete propagated-current readings, without positive Ward
weight. The strict inward positivity argument was supplied by this
note's author; `/root/signed_slope_bridge` supplied the stronger
quantitative comparison and its full proof in [inward]. It is cited
and checked here without claiming the companion result a second time.

Consequently completion of the scalar signed square along the entire
opposite-cut `gamma_0 chi` is legitimate at every inward cut. Its
positive denominator is exactly the left side of (6). This does not
turn the indefinite full quadratic form into a norm. The bound below
instead uses ordinary positive Hilbert--Schmidt norms throughout.

## 3. Move the complete centered derivative onto the residual

The exact six-step representatives are
\[
\begin{aligned}
T_{\chi,\mathrm{padded}}^{(6)}&=T^2T_\chi^{(2)}T^2,\\
T_{\partial_0^c\chi,\mathrm{padded}}^{(6)}
 &=T T_{\partial_0^c\chi}^{(4)}T,\\
T_{\partial_0^c\Phi}^{(6)}&=\frac12[T^2,T_\Phi^{(4)}].
\end{aligned}
\tag{8}
\]
All factors outside these marks in a norm at cut `s` have exponents
`(s-6)/2` and `(N-s-6)/2`. In particular the first line gives exactly
the original propagated current column:
\[
T^{(s-6)/2}T^2T_\chi^{(2)}T^2T^{(N-s-6)/2}
=T^{(s-2)/2}T_\chi^{(2)}T^{(N-s-2)/2}.
\tag{9}
\]
There is no new current denominator or changed external state.

The centered derivative has the real ordered-pair multiplier
`(lambda_r/lambda_s-lambda_s/lambda_r)/2`. It commutes with (2).
Thus selfadjunction in the full marked form and opposite temporal
transport give the exact identity
\[
\begin{aligned}
&\operatorname{Re}\left\langle\partial_0^c\chi,
 [G_+(t)I+(\partial_0^c c_1(t))\gamma_0]\Phi\right\rangle_t\\
&=\operatorname{Re}\left\langle
 [G_+(t)I+(\partial_0^c c_1(t))\gamma_0]\chi,
 \partial_0^c\Phi\right\rangle_t.
\end{aligned}
\tag{10}
\]
The right side also equals the Hilbert--Schmidt pairing of the first
column at norm cut `t+2k` and the second at norm cut `t-2k`. Their
opposite powers cancel. Formula (8), with (5), proves (10) without
assuming a bounded inverse transfer. The six-step source has only
finite centered shifts of the complete four-step source; the original
source bounds give its Hilbert--Schmidt domain.

The two full derivative-current anchors have the exact paired readings
\[
\begin{aligned}
\left\langle
 [G_+(t)I+(\partial_0^c c_1(t))\gamma_0]\chi,
 \partial_0^c\chi\right\rangle_t
 &=-G_+(t)^2+(\partial_0^c c_1(t))^2,\\
\left\langle
 [G_+(t)I+(\partial_0^c c_1(t))\gamma_0]\chi,
 \gamma_0\partial_0^c\chi\right\rangle_t&=0.
\end{aligned}
\tag{11}
\]
These are exact signed readings; no absolute value has replaced the
first. Both remain (11) after opposite shifts of the two columns.

## 4. Explicit bound with its signed center retained

For any complex field-independent scalars `v_1,v_2`, (10)--(11) and
ordinary positive Hilbert--Schmidt Cauchy give
\[
\boxed{\begin{aligned}
&\operatorname{Re}\left\langle\partial_0^c\chi,
 [G_+(t)I+(\partial_0^c c_1(t))\gamma_0]\Phi\right\rangle_t\\
&\le-\operatorname{Re}v_1
 [G_+(t)^2-(\partial_0^c c_1(t))^2]\\
&\quad+
\left\{[G_+(t)^2+(\partial_0^c c_1(t))^2]c_2(t+2k)
 +2G_+(t)(\partial_0^c c_1(t))c_1(t+2k)\right\}^{1/2}\\
&\hspace{35pt}\times
\left\|\partial_0^c\Phi-v_1\partial_0^c\chi
                    -v_2\gamma_0\partial_0^c\chi\right\|_{t-2k}.
\end{aligned}}
\tag{12}
\]
The norm on the last line is the original *unweighted* positive source
norm. The first norm is the whole original propagated current, with
the explicit square of its fixed signed reader. Formula (12) is valid
whether (2) is positive, singular, or indefinite.

There is an exact stronger form. In the following display all entries
in the matrix and column are evaluated at `s=t-2k`. Determine the two
scalars by the complete two-by-two linear system
\[
\begin{pmatrix}
\|\partial_0^c\chi\|_s^2
 &\langle\partial_0^c\chi,\gamma_0\partial_0^c\chi\rangle_s\\
\langle\partial_0^c\chi,\gamma_0\partial_0^c\chi\rangle_s
 &\|\partial_0^c\chi\|_s^2
\end{pmatrix}
\binom{v_1}{v_2}
=\binom{
\langle\partial_0^c\chi,\partial_0^c\Phi\rangle_s
}{
\langle\gamma_0\partial_0^c\chi,\partial_0^c\Phi\rangle_s
}.
\tag{13}
\]
This matrix is strictly positive. Indeed the complete derivative current
is nonzero by [slope]; its coherent adjoint interchanges the two gamma
signs. Since both thermal orientations have strictly positive weights,
\[
\|\partial_0^c\chi\|_s^2>
|\langle\partial_0^c\chi,\gamma_0\partial_0^c\chi\rangle_s|.
\tag{14}
\]
The claim includes all output spinors; it does not rely on the corrected
filled-state test discussed in [frame].

With the unique coefficients (13), replace the middle square-root
factor in (12) by the smaller factor
\[
\boxed{\begin{aligned}
\Bigg\{&[G_+(t)^2+(\partial_0^c c_1(t))^2]c_2(t+2k)
 +2G_+(t)(\partial_0^c c_1(t))c_1(t+2k)\\
&-\frac{[G_+(t)^2-(\partial_0^c c_1(t))^2]^2
                    \|\partial_0^c\chi\|_{t-2k}^2}
 {\|\partial_0^c\chi\|_{t-2k}^4
  -\langle\partial_0^c\chi,
                 \gamma_0\partial_0^c\chi\rangle_{t-2k}^{\,2}}
\Bigg\}^{1/2}.
\end{aligned}}
\tag{15}
\]
The braces are nonnegative. To prove the improvement, complete both
complex scalar squares in the full Hilbert--Schmidt space using the
two transported derivative-current columns. Equations (11) give the
reader's two coefficients exactly. Equation (13) makes the remaining
source orthogonal to those two complete columns. The paired center is
the first term in (12); the squared reader remainder is (15); the
squared source remainder is the norm in (12). Cauchy on these two
remainders proves the assertion. Every vector still has all original
physical and spinor entries. This is a scalar square-completion
identity, with no modification of the physical source family.

The two ordinary derivative-current entries in (13)--(15) are already
explicit original neighboring-clock readings:
\[
\begin{aligned}
\|\partial_0^c\chi\|_s^2
 &=\frac14[c_2(s+2)+c_2(s-2)-2c_2(s)],\\
\langle\partial_0^c\chi,\gamma_0\partial_0^c\chi\rangle_s
 &=\frac14[c_1(s+2)+c_1(s-2)-2c_1(s)].
\end{aligned}
\tag{16}
\]
The complete complex mixed readings in (13) remain; they are not
replaced by their real parts before solving the system.

The earlier opposite-cut subtraction of any complex scalar times
`gamma_0 chi` changes only `v_2` in (13). It leaves `v_1`, the source
remainder, (15), the signed center, and the upper bound exactly
unchanged. Subtracting a scalar times the original `chi` changes only
`v_1`; its nonzero pairing is explicitly paid by the first term of (12).
No new null direction is asserted for that operation.

## 5. Original signed endpoint criterion and limitation

Substitute the whole source (4) in (12), with coefficients (13) and
the improved factor (15). The original identity remains exactly
\[
\begin{aligned}
\frac32\frac{P_N(-1/2,4\log N)}{Z_N^2}
={}&-\left\langle\partial_0^c\chi,
 [G_+(t)I+(\partial_0^c c_1(t))\gamma_0]\partial_0^c\chi
 \right\rangle_t\\
&+\operatorname{Re}\left\langle\partial_0^c\chi,
 [G_+(t)I+(\partial_0^c c_1(t))\gamma_0]\Phi\right\rangle_t.
\end{aligned}
\tag{17}
\]
Thus the explicit signed center plus the product (15) and the complete
source remainder in (12), minus the first quadratic form in (17), is
an actual one-sided upper bound for `3 P_N/(2 Z_N^2)`. It is valid even
when the Ward matrix or that first quadratic form is not positive.
A strictly negative value would establish the original endpoint at
that cutoff without first proving positive Ward weight.

The required microscopic estimate is now the original unweighted form
\[
\left\|
 (\partial_0^c)^2\chi
 +\frac34\gamma_0\partial_0^c(\chi^E-\chi^B)
 -v_1\partial_0^c\chi-v_2\gamma_0\partial_0^c\chi
\right\|_{t-2k}^2,
\tag{18}
\]
together with its two mixed readings (13), at the signed scale in (17).
The derivation retains the differentiated and cubic terms inside (18).
It does not estimate them by a new outer-cut operator acting on a
different state. No sufficient smallness for (18) at `beta=4 log N`
is proved here. Therefore B08.3.3 and the canonical score are unchanged.

The November donor [Calibration.lean][calibration],
`SourceRead.TaperHol.test` (lines 99--105) and `Calibration.Transported`
(lines 167--171), requires the marked and unmarked densities on the
same run. Equations (8)--(18) preserve exactly that discipline for
the original signed Majorana normalization. No QCD mass or continuum
claim is imported from those definitions.

## 6. Verification

The adjacent verifier checks exact complex rational fixtures on every
state of a complete two-mode Fock space, all four spinor outputs,
both thermal orientations, and independently paired Ward histories.
Its scalar/matrix arithmetic helpers and complete test-source
construction are imported only from the hash-verified immutable
opposite-cut verifier; the new six-step duality, signed anchor,
two-direction completion, negative-weight cases, inward comparisons,
and refit invariances are separately implemented here.

All source bytes are checked against the adjacent manifest before
loading any helper. Execute

```sh
python3 -I -B verify_signed_propagated_current.py \
  --source-cache /absolute/path/to/source-cache \
  --output signed_propagated_current_receipt.json
```

The finite checks are algebraic support. They do not perform the
interacting Wilson Haar integral, prove the missing signed smallness,
or constitute formal proof-assistant certification.

The executed run passed **11,700 new exact assertions**, with **15,360
inherited complete-source adjunction/parity checks**, on **20 complete
models**, **75 opposite cuts**, and **5,120 independently ordered
history pairs**. Twelve models have positive Ward weight, four have
exactly singular Ward weight, and four have indefinite Ward weight
and negative original weighted derivative energy. All six immutable
source files were verified before loading the arithmetic helpers.

[opposite]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c10364a0abfb281db807ac599dd32e61ef0a7814/n1/research/november_b08_ward_sign_20261202/opposite_cut_refit/full_opposite_cut_refit.md
[slope]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/spectral_reader_slope.md
[frame]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/native_reader_frame_correction.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean

[inward]: inward_current_lower_bound.md
