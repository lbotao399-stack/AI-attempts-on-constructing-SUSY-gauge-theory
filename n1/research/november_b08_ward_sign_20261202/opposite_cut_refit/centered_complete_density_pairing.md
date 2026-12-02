# Centered complete density force in the original Ward pairing

2 December 2026. Task cliff40-16, Issue 150, original Wilson--Majorana
B08.3.3. Human operator: Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/transverse_density`. Scientific input PR292
`b598450bd1cd74a22597e4b5b17528f2383b9962`; November opposite-cut donor
PR268 `7173d3e10f20a3a8eb6522084cb1901fc5aaf7cb`.
Concurrent inherited supplier: PR292
`36a8350b928c93aa84a1be1c319dff7405d2d341`.
Distinct review is recorded separately.

**Result and inheritance.** The concurrent
[spectral transport calculation][leakage], equations (11)--(12), already
proves the sharp complete density-force derivative constant
\[
 \frac8{3(3+2\sqrt2)}<\frac12.
\]
Its equations (18)--(20) already prove the full heavy recovery and
spatial cancellation. Those bounds and identities are inherited here,
with supporting calculations retained for the source signs and orders.
They are not claimed again as new results.

The additions are the positive full-output matrix-square factorization,
the signed complete electric self-pairing with its explicit full magnetic
cross term, the opposite-cut application with the original Ward pairing
unchanged, and the restored-prefactor norm diagnostic (18a). The entire
rooted spatial summand remains. None proves the negative Ward numerator.

The basic opposite-cut quotient and scalar refitting are inherited from
[the November note][opposite] and the concurrent original-reader theorem.
They are not new contributions of this note. The new calculation concerns
the signed and opposite-cut uses of the full microscopic density
multipliers, with the additional scope just stated.

## 1. Complete source meanings

Use \(m=-1/2\), \(\beta=4\log N\), \(t=N/3\), \(3\mid N\), \(N\ge36\).
All definitions and normalization factors of
[the complete density-transfer theorem][density] are retained.

The symbols \(\Phi,\Psi\) below are complete marked sources in the
existing source-form notation. Here \(\Phi\) is the full one-slice
density-force source of that theorem's equations (16)--(17).
Its two original coherent expressions are
\[
 \big(F_\kappa^{-1/2}cF_\kappa^{1/2}\big)
 M_g^{-1}\big(D(vF_\kappa)\big)M_g^{-1},
 \qquad
 M_g^{-1}\big(D(vF_\kappa)\big)M_g^{-1}
 \big(F_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2}\big).
 \tag{1}
\]
Both appear together with the entire original color/site/direction sum,
the original \(\gamma_0\gamma_i\) coefficient, the same \(1/\beta\),
and both outer transfers. The first and second expressions have their
original distinct orders. The differentiated density in (1) contains
the spatial Wilson force and all quadratic Majorana-density derivatives;
multiplication by the coherent row retains their linear and cubic terms.
It is not identified with the entire four-dimensional Ward force.

The source \(\Psi\) means the **entire second summand** of equations
(16)--(17), including its displayed spectral multipliers and the complete
rooted spatial column. Before those multipliers, the two ordered
spatial expressions are exactly
\[
\begin{aligned}
 &[W_sF_\kappa^{-1/2}cF_\kappa^{1/2}
    +A_{\rm can}^\dagger F_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2}]
       (2M_gDM_g^{-1}),\\
 &(2M_g^{-1}DM_g)
 [W_sF_\kappa^{1/2}(c^\dagger)^TF_\kappa^{-1/2}
    -A_{\rm can}F_\kappa^{-1/2}cF_\kappa^{1/2}].
\end{aligned}
\tag{2}
\]
The Haar derivative remains rooted at its original site, color and
direction after the matrices \(W_s,A_{\rm can}\) act. No derivative or
source coefficient is transferred to a different root. The complete
normalization and both original coherent orders are the same as in (1).

The existing source theorem bounds the norm of \(\Psi\) by twice that
of the complete raw rooted column (2), in any of the admitted two-arc
forms with the original positive reader weight. It does not compare
(2) with the full current. This existing coefficient two is not improved
or recredited here.

## 2. Exact centering of the full-spinor force multiplier

The two positive transfer eigenvalues in an ordered pair are the existing
\(\lambda_r,\lambda_s\). Combining the two native spin coefficients of
the density theorem, without removing any spinor output, gives the
inherited complete multiplier of [the concurrent calculation][leakage],
equation (6), in the following equivalent full-matrix form:
\[
\begin{aligned}
 &(T_{\Phi_a}-T_{\Psi_a})_{rs}\\
 &\quad=-
 \left(
 [3(\lambda_r-\lambda_s)I+(\lambda_r+\lambda_s)\gamma_0]\,
 [3(\lambda_r+\lambda_s)I+(\lambda_r-\lambda_s)\gamma_0]^{-1}
 \right)_{ab}(T_{\chi^E_b})_{rs}.
\end{aligned}
\tag{3}
\]
The inverse is a full four-by-four output matrix. Its denominator is
strictly positive because
\(3(\lambda_r+\lambda_s)-|\lambda_r-\lambda_s|>0\).

The original centered derivative multiplier is
\((\lambda_r/\lambda_s-\lambda_s/\lambda_r)/2\).
Subtracting the full equal-eigenvalue coefficient in (3) therefore
gives the exact identity
\[
\boxed{\begin{aligned}
 &(T_{\Phi_a}+\tfrac13\gamma_{0,ab}T_{\chi^E_b}-T_{\Psi_a})_{rs}\\
 &=-\left(
 \frac{16\lambda_r\lambda_s}{3(\lambda_r+\lambda_s)}
 [3(\lambda_r+\lambda_s)I
        +(\lambda_r-\lambda_s)\gamma_0]^{-1}
 \right)_{ab}
 (T_{\partial_0^c\chi^E_b})_{rs}.
\end{aligned}}
\tag{4}
\]
The derivative notation in (4) denotes the original marked derivative
in its complete two-arc form, or equivalently its four-step padding.
There is no bounded inverse-transfer assumption.

A direct check before dividing any coefficient is
\[
\begin{aligned}
 &-3[3(\lambda_r-\lambda_s)I+(\lambda_r+\lambda_s)\gamma_0]\\
 &\quad+\gamma_0[3(\lambda_r+\lambda_s)I
                    +(\lambda_r-\lambda_s)\gamma_0]
 =-8(\lambda_r-\lambda_s)I .
\end{aligned}
\tag{5}
\]
The factor
\(16\lambda_r\lambda_s/[3(\lambda_r+\lambda_s)]\)
times the centered derivative is
\(8(\lambda_r-\lambda_s)/3\), including at equal eigenvalues by direct
continuity of the original expressions. Thus (5) proves (4) on every
complete ordered pair.

## 3. Inherited sharp bound and signed electric form

The sharp norm bound is inherited from [the concurrent calculation][leakage],
equations (11)--(12). Keeping its sign in the full output matrix gives
\[
\boxed{
0\prec
 \frac{16\lambda_r\lambda_s}{3(\lambda_r+\lambda_s)}
 [3(\lambda_r+\lambda_s)I
        +(\lambda_r-\lambda_s)\gamma_0]^{-1}
 \preceq \frac8{3(3+2\sqrt2)}I<\frac12 I .
}
\tag{6}
\]
The following exact positive matrix square supplies a full-spinor
factorization of that inherited sharp inequality:
\[
\begin{aligned}
&\frac8{3+2\sqrt2}(\lambda_r+\lambda_s)
 [3(\lambda_r+\lambda_s)I+(\lambda_r-\lambda_s)\gamma_0]
 -16\lambda_r\lambda_s I\\
&\qquad=
 [(6-4\sqrt2)(\lambda_r+\lambda_s)I
                 +2(\lambda_r-\lambda_s)\gamma_0]^2
 \succeq0.
\end{aligned}
\tag{7}
\]
Only \(\gamma_0^\dagger=\gamma_0\) and \(\gamma_0^2=I\) enter (7).
No field or spinor subspace is discarded. The coefficient is sharp
for unrestricted positive transfer pairs: the square in (7) acquires
a zero eigenvalue at \(\lambda_r/\lambda_s=\sqrt2\) and at its reciprocal.
This is sharpness of the universal multiplier bound, not a claim that
the original interacting spectrum contains such a pair.

The strict comparison with \(1/2\) is equivalent to
\(7<6\sqrt2\), which follows from the exact inequality \(49<72\).

Let every weighted form below use the original matrix
\[
 G_+I+(\partial_0^cc_1)\gamma_0
 \tag{8}
\]
evaluated at \(t\), under the original positive-weight premise
\(G_+>|\partial_0^cc_1|\). Its coefficients remain fixed when a cut moves.
The matrix in (6) commutes with (8), and the original two-arc spectral
weights are nonnegative. Equations (4)--(6) give
\[
\boxed{
 \|\Phi+\tfrac13\gamma_0\chi^E-\Psi\|_{s,\,[G_+I+(\partial_0^cc_1)\gamma_0]}
 \le\frac8{3(3+2\sqrt2)}
             \|\partial_0^c\chi^E\|_{s,\,[G_+I+(\partial_0^cc_1)\gamma_0]} .
}
\tag{9}
\]
This holds at every admitted cut \(s\) at which the original padded
forms are finite. It is a bound for the complete source, not for an
individual color, coherent order or background. At the original clock
it is the inherited norm bound specialized to the complete electric
source. Its proof also permits the frozen-weight cuts used below.

More information is retained by the signed form:
\[
\boxed{\begin{aligned}
 -\frac8{3(3+2\sqrt2)}
      \|\partial_0^c\chi^E\|_{s,\,[G_+I+(\partial_0^cc_1)\gamma_0]}^2
 &\le
 \operatorname{Re}\langle\partial_0^c\chi^E,
 [G_+I+(\partial_0^cc_1)\gamma_0][\Phi+\tfrac13\gamma_0\chi^E-\Psi]\rangle_s
 \le0 .
\end{aligned}}
\tag{10}
\]
The right inequality follows from the negative of the positive matrix
in (4), not from a triangle inequality. In particular its sign is valid
for the actual complete signed-law transfer representation.

For the full derivative current, the exact additional term is
\[
\begin{aligned}
&\operatorname{Re}\langle\partial_0^c\chi,
 [G_+I+(\partial_0^cc_1)\gamma_0][\Phi+\tfrac13\gamma_0\chi^E-\Psi]\rangle_t\\
&=\operatorname{Re}\langle\partial_0^c\chi^E,
 [G_+I+(\partial_0^cc_1)\gamma_0][\Phi+\tfrac13\gamma_0\chi^E-\Psi]\rangle_t\\
&\quad+\operatorname{Re}\langle\partial_0^c\chi^B,
 [G_+I+(\partial_0^cc_1)\gamma_0][\Phi+\tfrac13\gamma_0\chi^E-\Psi]\rangle_t .
\end{aligned}
\tag{11}
\]
The last line is the full electric/magnetic derivative cross form.
It has not been set to zero or assigned the sign of the first line.
Its magnitude is at most the constant in (9) times the product of
the two complete derivative norms at this same cut.

## 4. Opposite-cut refitting keeps the original bilinear identity

For an allowed temporal shift \(k\) of either sign, use \(t+2k\) for the reader column
and \(t-2k\) for the force column. The original padded arcs remain
nonnegative; \(|k|\le(t-4)/2\) suffices. Real and half-integer shifts
are defined by the same positive-transfer functional calculus. These
auxiliary cut positions do not redefine the original Ward clock.
Their spectral factors
\((\lambda_r/\lambda_s)^k\) and
\((\lambda_r/\lambda_s)^{-k}\) cancel in the full bilinear sum.
Neither the original Ward pairing nor the coefficients in (8) change.

The entire scalar fit at the opposite cut uses
\[
 \frac{\langle\gamma_0\chi,[G_+I+(\partial_0^cc_1)\gamma_0]\Phi\rangle_{t-2k}}
      {\langle\gamma_0\chi,[G_+I+(\partial_0^cc_1)\gamma_0]\gamma_0\chi\rangle_{t-2k}} .
 \tag{12}
\]
It is one field-independent complex scalar for the whole source.
The correspondingly transported derivative reader pairs to zero with
the original full null source at that opposite cut. Therefore (12)
can be subtracted without changing the original force pairing.
The November opposite-cut theorem already establishes this algebra;
the current statement applies it to the complete microscopic source
in (1)--(4).

The original two-reader identity is
\[
 \operatorname{Re}\langle\partial_0^c\chi,
 [G_+I+(\partial_0^cc_1)\gamma_0]\gamma_0\chi^E\rangle_t=P/Z_N^2 .
 \tag{13}
\]
Thus the density calculation supplies the following actual bilinear
bound, with the original numerator and original weight:
\[
\boxed{\begin{aligned}
\left|
 \operatorname{Re}\langle\partial_0^c\chi,[G_+I+(\partial_0^cc_1)\gamma_0]\Phi\rangle_t
 +\frac13\frac P{Z_N^2}
 -\operatorname{Re}\langle\partial_0^c\chi,[G_+I+(\partial_0^cc_1)\gamma_0]\Psi\rangle_t
\right|
&\le\frac8{3(3+2\sqrt2)}
 \|\partial_0^c\chi\|_{t+2k,\,[G_+I+(\partial_0^cc_1)\gamma_0]}
 \|\partial_0^c\chi^E\|_{t-2k,\,[G_+I+(\partial_0^cc_1)\gamma_0]} .
\end{aligned}}
\tag{14}
\]
It is valid with the full opposite-cut scalar refits because those
refits preserve each pairing. The entire spatial term in (14) remains.

The multiplier in (4) commutes with temporal transport and with (8).
It need not preserve the one-dimensional line generated by
\(\gamma_0\chi\). Consequently one cannot move a null subtraction through
that multiplier and replace the last factor in (14) by the separately
fitted electric derivative norm without an additional calculation.
Refitting the **whole** force source is the operation justified by
(12).

All equalities and estimates hold in the full signed-law positive
transfer representation. The original numerator still multiplies its
independently integrated readers. No equality of their underlying gauge
histories is used.

## 5. Exact full-residual cancellation prevents a false absorption claim

The full heavy recovery and spatial cancellation in this section are
inherited from [the concurrent calculation][leakage], equations
(18)--(20). We retain their full-matrix form to check the centered
signed estimate against the original force prefactor.

The complete four-step electric residual in the density theorem has
force coefficient
\[
 -\left[\frac12\left(\frac{\lambda_r}{\lambda_s}
                         +\frac{\lambda_s}{\lambda_r}\right)
                     +\frac54\right]
 \tag{15}
\]
when expressed in the common original marked-pair units.
The raw spatial coefficient is
\[
 -\frac12\left(\frac{\lambda_r}{\lambda_s}
                         -\frac{\lambda_s}{\lambda_r}\right)I
 +\left[\frac12+\frac12\left(\frac{\lambda_r}{\lambda_s}
                         +\frac{\lambda_s}{\lambda_r}\right)\right]\gamma_0 .
 \tag{16}
\]
The entire spatial multiplier used in \(\Psi\) is
\[
 2[-(\lambda_r-\lambda_s)I+(\lambda_r+\lambda_s)\gamma_0]
 [3(\lambda_r+\lambda_s)I+(\lambda_r-\lambda_s)\gamma_0]^{-1}.
 \tag{17}
\]
Multiplying (17) by minus (15) gives exactly (16). Therefore substituting
the complete force relation cancels the explicit rooted spatial
summands in the electric residual. The remaining coefficient is exactly
\[
 \frac12\left(\frac{\lambda_r}{\lambda_s}
                         -\frac{\lambda_s}{\lambda_r}\right)I
 +\frac34\gamma_0 .
 \tag{18}
\]
It is the original electric heavy residual. This cancellation is an
exact consistency identity; it has not made that residual small.

In fact, multiplying the positive matrix in (4) by minus the force
coefficient (15) gives exactly
\[
 I-\frac{\lambda_r-\lambda_s}{3(\lambda_r+\lambda_s)}\gamma_0.
 \tag{18a}
\]
Its full operator norm is
\(1+|\lambda_r-\lambda_s|/[3(\lambda_r+\lambda_s)]\), which lies
between one and \(4/3\). Thus the complete four-step force prefactor
removes the subunit contraction in (6). This algebraic observation
does not depend on a choice of temporal cut.

For example centering the coefficient in (15) at equal eigenvalues
appears to isolate
\[
 \frac38\gamma_0\chi+\frac38\gamma_0(\chi^E-\chi^B)
\]
in the full heavy residual. After the exact cancellation just checked,
the remaining source is precisely
\[
 \partial_0^c\chi-\frac34\gamma_0\chi^B .
 \tag{19}
\]
Thus this apparent coefficient \(3/8<3/4\) does not supply the missing
remainder estimate in the inherited one-sided criterion.

The complete compact spatial-zero contribution gives an exact
consistency test. Its full heavy residual and spatial column vanish,
while its electric and magnetic norms remain nonzero with the original
coefficients \(2/3,1/3\). In the decomposition just described, the
transverse remainder (19) equals \(-3/4\) times the electric transverse
source. An absolute norm estimate therefore reaches, but does not
strictly beat, the threshold \(3/2-2(3/8)=3/4\), even though the complete
zero contribution has the favorable original numerator sign.
This tests the proposed absorption step only; all modes remain in the
claimed source identities and the actual sign problem.

The new signed form (10) retains information which that absolute-value
step discards. To use it for the original full current, the cross form
in (11), the entire \(\Psi\), and the complete magnetic companion still
require a joint estimate. The existing same-source plaquette and
kinetic forms do not identify these changed internal marks with
outer-cut multipliers.

## 6. Verification, prior scope, and missing physical statement

The adjacent verifier checks the full rational multiplier identities,
the exact positive matrix square (7), the sharp algebraic coefficient,
both native spatial multipliers, their complete four-step cancellation,
and full four-output finite bilinear forms with opposite cuts and
complex scalar refitting. It retains both arc orientations and every
state of its declared finite Fock model. Its fixtures are algebra
checks, not Wilson gauge quadrature.

The manifest `centered_density_sources.json` binds seven immutable
sources, including the already published opposite-cut quotient and the
concurrent spectral transport supplier. The checker verifies their
bytes before its finite calculations. Checks of the inherited sharp
constant and heavy/spatial identities are supporting algebra checks,
not additional new theorems.

The author replay passed **3,145 exact assertions** on **18 complete
cut fixtures**, including both cut directions and the half-step shift
with reader cut \(11\), force cut \(13\), at original \(t=12\).
Every fixture retains all four Fock states and all four spinor outputs.
Run with the complete manifest-pinned cache:

```sh
python3 -I -B verify_centered_density_pairing.py \
  --source-cache /absolute/path/to/source-cache \
  --output centered_density_receipt.json
```

No complete initial or opposite-cut residual bound below the required
signed scale is established. The original slope premise and
\[
 P_N(-1/2,4\log N)<0\qquad(3\mid N,\ N\ge36)
\]
remain unproved. No score change is requested.

[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
[opposite]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7173d3e10f20a3a8eb6522084cb1901fc5aaf7cb/n1/research/openai_november_reproduction_20261201/ward_mass/WARD_OPPOSITE_CUT_QUOTIENT.md
[leakage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/36a8350b928c93aa84a1be1c319dff7405d2d341/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/spectral_transport_leakage.md
