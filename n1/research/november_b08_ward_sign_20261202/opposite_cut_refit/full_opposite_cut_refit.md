# Full opposite-cut refitting with the original Ward pairing

2 December 2026. Human operator: Li Botao.
Author: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/transverse_identity`.
Task `cliff40-16`, Issue 150, PR292.
Scientific parent: `b598450bd1cd74a22597e4b5b17528f2383b9962`.

**Result.** Opposite thermal shifts preserve the exact original null
pairing while allowing a new scalar fit at the opposite cut. The
full-spinor fitted coefficient contains an additional cross-slope
term when the original Ward weight is frozen. The complete
opposite-cut residual square and the exact refitting gain are
calculated below. A general additional source operator still needs
its own adjoint-null identity.

The scalar opposite-cut Cauchy bound is inherited from
[the PR268 opposite-cut note][opposite]. The original full null
identity and its same-cut determinant are inherited from
[the complete transverse theorem][null]. Neither is claimed anew.
The new calculation is their exact complete-source specialization
with the frozen original reader, the cross-slope terms, and the
explicit fixed-pairing test.

## 1. Unchanged sources, normalization and admissible cuts

Keep
\[
m=-\frac12,\qquad \beta=4\log N,\qquad
3\mid N,\quad N\ge36,\qquad t=N/3.
\tag{1}
\]
Use the original full currents, all four output spinor positions,
the original signed vacuum \(Z_N\), and the original positive
transfer \(T\). The complete centered derivative and centered
padding are the four-step source operators of [padding]:
\[
\begin{aligned}
T_{\partial_0^c\chi}^{(4)}
 &=\frac12[T^2,T_\chi^{(2)}],\\
T_{\chi,\mathrm{padded}}^{(4)}
 &=T T_\chi^{(2)}T,\\
T_{\gamma_0\chi,\mathrm{padded}}^{(4)}
 &=\gamma_0T T_\chi^{(2)}T.
\end{aligned}
\tag{2}
\]
The full heavy residual is represented by the complete four-step
linear combination
\[
T_{\partial_0^c\chi}^{(4)}
+\frac34\gamma_0
 [T_{\chi^E,\mathrm{padded}}^{(4)}
  -T_{\chi^B,\mathrm{padded}}^{(4)}].
\tag{3}
\]
All differentiated, cubic, spatial and curvature terms required to
represent (3) through the microscopic equations remain in it.

The original physical two-arc form is denoted
\(\langle\Phi,\Psi\rangle_s\) at separation \(s\), as in [null].
Four-step representatives mean exactly
\[
\frac1{N^3Z_N}\sum_a
 \operatorname{Tr}_{\rm phys}
 [T^{N-s-4}(T_{\Phi_a}^{(4)})^\dagger
                  T^{s-4}T_{\Psi_a}^{(4)}].
\tag{4}
\]
For the padded currents (4) equals their original two-step form
by the two explicit outer transfer factors in (2).

The existing readers \(c_1(s),c_2(s),G_+(s)\) retain their definitions
in [null]. In particular,
\[
G_+(s)=-\partial_0^cc_2(s),\qquad
\langle\chi,\partial_0^c\chi\rangle_s=-G_+(s),\qquad
\langle\chi,\gamma_0\partial_0^c\chi\rangle_s
       =\partial_0^cc_1(s).
\tag{5}
\]
The two electric/full derivative readings are explicitly
\[
\tau_1(s)=\operatorname{Re}\langle\partial_0^c\chi,\chi^E\rangle_s,
\qquad
\tau_2(s)=\operatorname{Re}\langle\partial_0^c\chi,
                                   \gamma_0\chi^E\rangle_s,
\tag{5a}
\]
from equation (22) of [the original orientation theorem][orientation].
All scalar coefficients in the Ward weight remain evaluated at the
original \(t\). Assume its original strict positivity condition
\[
G_+(t)>|\partial_0^cc_1(t)|.
\tag{6}
\]
No assertion of (6) for the interacting prescribed coupling is made.

Let \(j,k\) be real cut shifts, using positive-transfer functional
calculus, with
\[
2|j|\le t-4,\qquad 2|k|\le t-4.
\tag{7}
\]
The four-step columns have only nonnegative powers:
\[
T^{(t-4)/2+j}T_{\Phi_a}^{(4)}
                       T^{(N-t-4)/2-j}.
\tag{8}
\]
Their full Hilbert--Schmidt products are finite by the complete
source bounds and (2)–(3). Thus the argument uses no bounded inverse
transfer. The values \(s\) used in these positive forms may be real. Their
reader functions mean the transfer interpolation (4), with the same
centered difference. In particular half-integer \(k\) gives integer
norm cuts \(t-2k,t+2k\). More general domains are allowed whenever
the same closed forms exist; (7) is an explicit sufficient domain.

## 2. Exact cross-cut pairing and its null condition

Cyclicity of the full trace, with all four outputs retained, gives
\[
\begin{aligned}
&\frac1{N^3Z_N}\sum_a
 \Big\langle
 T^{(t-4)/2+j}T_{\Phi_a}^{(4)}
                      T^{(N-t-4)/2-j},\\
&\hspace{45pt}
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\,
 T^{(t-4)/2+k}T_{\Psi_a}^{(4)}
                      T^{(N-t-4)/2-k}
 \Big\rangle_2\\
&=\left\langle\Phi,
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\Psi
 \right\rangle_{t+j+k}.
\end{aligned}
\tag{9}
\]
Here \(\langle\cdot,\cdot\rangle_2\) is the full Hilbert--Schmidt
inner product; the output matrix acts before the displayed output
sum. Formula (9) is the complete-source placement identity of
[mixed], now used with the original frozen Ward reader.

Taking \(\Phi=\partial_0^c\chi\) and \(\Psi=\gamma_0\chi\) gives
the explicit cross-slope identity
\[
\boxed{
\left\langle\partial_0^c\chi,
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\gamma_0\chi
\right\rangle_{t+j+k}
=
G_+(t)\partial_0^cc_1(t+j+k)
-(\partial_0^cc_1(t))G_+(t+j+k).
}
\tag{10}
\]
It is a complex equality whose value is real.

Taking the first shift in (9) to be \(+k\) and its second shift
to be \(-k\) makes the right side of (10) zero. Therefore subtracting
**any one complex scalar multiple of the whole transported original
null reader** from the opposite-cut residual leaves the original
Ward pairing exactly unchanged. The scalar may be refitted in the
opposite norm. It remains independent of the gauge fields and of
the two independent histories being integrated.

For general shifts, changing that scalar from \(v_1\) to another
complex value changes the pairing by minus their difference times
the explicit cross-slope in (10). Thus shifting both columns to the
same opposite cut does not generally preserve the original pairing.
Its null condition is the vanishing of (10), not the original
same-clock cancellation alone.

## 3. The complete minimizing coefficient at the opposite cut

The opposite-cut scalar fit uses the full norm at \(t-2k\), with
the original weight still evaluated at \(t\). The complete null
reader has squared norm
\[
G_+(t)c_2(t-2k)+(\partial_0^cc_1(t))c_1(t-2k)>0.
\tag{11}
\]
Strict positivity follows from (6), the nonzero original current,
and injectivity of the positive transfer. The [complete source
theorem][source] supplies the nonzero current; the Wilson convolution and
the invertible finite-volume density supply the transfer
injectivity. No lower bound uniform in the cut is asserted here.

The unique minimizing scalar to subtract from
\(\partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B)\), in the full
opposite-cut norm, is
\[
\boxed{\begin{aligned}
&\frac{
G_+(t)\partial_0^cc_1(t-2k)
-(\partial_0^cc_1(t))G_+(t-2k)}
 {G_+(t)c_2(t-2k)+(\partial_0^cc_1(t))c_1(t-2k)}
-\frac34\\
&\quad+\frac32
 \frac{\left\langle\chi,
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\chi^E
 \right\rangle_{t-2k}}
 {G_+(t)c_2(t-2k)+(\partial_0^cc_1(t))c_1(t-2k)} .
\end{aligned}}
\tag{12}
\]
The last inner product is generally complex. Both its real and
imaginary parts must be retained.

To prove (12), write the full residual as
\(\partial_0^c\chi+\frac32\gamma_0\chi^E-\frac34\gamma_0\chi\).
Its pairing against \(\gamma_0\chi\), in the frozen weight, is the
cross-slope (10) at \(t-2k\), plus \(3/2\) times the displayed
electric/full pairing, minus \(3/4\) times (11).
Dividing by (11) is precisely completion of the complex scalar
square.

The first line's cross-slope fraction vanishes at \(k=0\), recovering
the already published coefficient. It need not vanish at another
cut. Recomputing only the electric/full fraction while dropping
this term is not the minimizing refit for the complete residual
with the original weight frozen.

For any trial scalar \(v_1\), the difference between its opposite-cut
squared norm and the minimum is exactly (11) times the squared
absolute difference between \(v_1\) and (12). In particular choosing
the original \(k=0\) coefficient as that trial gives the exact
nonnegative refitting gain. The Ward pairing in Section 2 is
unchanged throughout this minimization.

## 4. Complete opposite-cut determinant formula

The matrices \(G(s)\) and \(H(s)\) are the existing complete
electric/magnetic Gram and its \(\gamma_0\) readout, evaluated at
the displayed separation. Their full complex cross entries remain.

The minimal squared opposite-cut residual is exactly the sum of the
following three terms:

\[
\begin{aligned}
&\left\langle\partial_0^c\chi,
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\partial_0^c\chi
 \right\rangle_{t-2k}\\
&\quad-
 \frac{[G_+(t)\partial_0^cc_1(t-2k)
       -(\partial_0^cc_1(t))G_+(t-2k)]^2}
 {G_+(t)c_2(t-2k)+(\partial_0^cc_1(t))c_1(t-2k)},
\end{aligned}
\tag{13}
\]

\[
\begin{aligned}
3\Bigg\{&
G_+(t)\tau_2(t-2k)+(\partial_0^cc_1(t))\tau_1(t-2k)\\
&-
 \frac{G_+(t)\partial_0^cc_1(t-2k)
       -(\partial_0^cc_1(t))G_+(t-2k)}
 {G_+(t)c_2(t-2k)+(\partial_0^cc_1(t))c_1(t-2k)}
 \operatorname{Re}\left\langle\chi,
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\chi^E
 \right\rangle_{t-2k}
\Bigg\},
\end{aligned}
\tag{14}
\]

\[
\frac94
\frac{\det[G_+(t)G(t-2k)+(\partial_0^cc_1(t))H(t-2k)]}
 {G_+(t)c_2(t-2k)+(\partial_0^cc_1(t))c_1(t-2k)}.
\tag{15}
\]

This follows by expanding the entire square after the unique scalar
subtraction, and applying the full two-current determinant identity
to its electric part. Equation (13) subtracts the complete null
component of the derivative at this cut. Equation (14) retains the
cross-slope correction to the derivative/electric pairing.
Equation (15) keeps the imaginary part of the electric/magnetic
Gram entry through its absolute square in the determinant.

At \(k=0\), the cross-slope vanishes, (14) is exactly
\(3P/Z_N^2\), and (13)–(15) reduce to equation (14) of [null].
At a different cut, (14) is not the original numerator.
The original numerator is instead retained by the opposite-shifted
pairing of Section 2. Confusing these two facts would change the
Ward clock.

## 5. The retained original numerator and the exact remaining estimate

Use the fitted coefficient (12), or any other single complex scalar,
in the opposite-cut full residual. The original identity remains
\[
\begin{aligned}
\frac32\frac{P_N(-1/2,4\log N)}{Z_N^2}
={}&-\left\langle\partial_0^c\chi,
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\partial_0^c\chi
 \right\rangle_t\\
&+\operatorname{Re}\frac1{N^3Z_N}\sum_a
 \Big\langle
 T^{(t-4)/2+k}T_{\partial_0^c\chi_a}^{(4)}
                     T^{(N-t-4)/2-k},\\
&\hspace{15pt}
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\,
 T^{(t-4)/2-k}
 \big[
 T_{\partial_0^c\chi}^{(4)}
 +\tfrac34\gamma_0(T_{\chi^E,\mathrm{padded}}^{(4)}
                  -T_{\chi^B,\mathrm{padded}}^{(4)})
 -v_1T_{\gamma_0\chi,\mathrm{padded}}^{(4)}
 \big]_a
 T^{(N-t-4)/2+k}
 \Big\rangle_2 .
\end{aligned}
\tag{16}
\]
The two trace histories in the original determinant remain
independent, as in its original derivation.

The inherited opposite-cut Cauchy argument bounds the second line
by the product of:

- the complete derivative norm at \(t+2k\), in the weight frozen at \(t\);
- the square root of the complete opposite-cut minimum (13)–(15).

A sufficient new physical estimate would make the square of that
product strictly smaller than the square of the unchanged original
derivative squared norm in the first line of (16).
This comparison is not proved for the interacting prescribed coupling.
The refitting step itself introduces no extra leakage term.

The exact derivative squared norm appearing in either factor is
\[
\begin{aligned}
\frac14\Big\{&
G_+(t)[c_2(s+2)+c_2(s-2)-2c_2(s)]\\
&+(\partial_0^cc_1(t))
 [c_1(s+2)+c_1(s-2)-2c_1(s)]\Big\},
\qquad s=t,\ t+2k.
\end{aligned}
\tag{17}
\]
Its coefficients are the original ones at \(t\), even when \(s\ne t\).
Thus all quantities needed to test the sufficient comparison have
an explicit unchanged-source form.

## 6. A further source operator needs its own adjoint-null condition

Let \(F\) be a complete bounded cut operator, using the notation of
the existing spatial-cut bounds. It may act on every color, Fock and
output spinor index, and need not commute with the original weight.
If a proposed source transport uses \(F\) on the opposite-cut null
column as well, the exact null condition becomes
\[
\begin{aligned}
0={}&\sum_a\Big\langle
 T^{(t-4)/2+k}T_{\partial_0^c\chi_a}^{(4)}
                     T^{(N-t-4)/2-k},\\
&\hspace{20pt}
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\,
 F\,T^{(t-4)/2-k}T_{\gamma_0\chi_a,\mathrm{padded}}^{(4)}
                     T^{(N-t-4)/2+k}
 \Big\rangle_2 .
\end{aligned}
\tag{18}
\]
Equivalently move the **whole ordered operator**
\(F^\dagger[G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\)
onto the first complete column. The order cannot be reversed.

For a change of the refitted scalar, the change of that pairing is
exactly minus the scalar change times (18). Hence (18) is the
necessary and sufficient condition for all scalar refits to preserve
that proposed Ward pairing. Pure opposite thermal shifts satisfy
it with \(F=I\) by (10). A generic gauge-dependent source operator
does not acquire it merely because its norm is bounded.

If this additional complete cut operator has a bounded inverse,
one can preserve the whole pairing by acting on the first column
with the exact ordered operator
\[
\frac{G_+(t)I-(\partial_0^cc_1(t))\gamma_0}
     {G_+(t)^2-(\partial_0^cc_1(t))^2}
 (F^{-1})^\dagger
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0].
\tag{19}
\]
Indeed \(F^\dagger[G_+(t)I+(\partial_0^cc_1(t))\gamma_0]\)
applied to that changed reader recovers the original weighted reader
exactly, in this order.
Its norm still requires an estimate. A bounded inverse of an
additional cut operator is a hypothesis of this optional statement;
it is not imposed on the physical transfer or on its long powers.

One may always fit the **whole changed residual** against the
unmodified opposite-cut original null reader, which retains (10).
That is different from transporting a previously subtracted source
through \(F\); the two ordered expressions differ by the whole
\(F\)-image of the null term. The full source identity or its
adjoint-null check is still required before using any inherited
same-cut relative error bound.

## Verification and scope

The adjacent exact verifier keeps every state of a declared complete
two-mode Fock transfer, every original spinor output, both thermal
orientations, and both independent histories. It checks the full
coherent adjunction before transport, all shifted pairings, the
cross-slope formula, complex fitted coefficients, their exact gains,
the determinant formula and the unchanged original Ward identity.
A complete positive operator mixing Fock and spinor indices tests
the necessity of the ordered adjoint-null condition.

The author execution passed **12,447 exact assertions** on **12 complete
finite models**, **96 opposite-cut fits**, **3,072 independently paired
ordered histories**, and **seven immutable source blobs**. The fixtures
include both integer and half-integer cut shifts, nonreal minimizing
coefficients, nonzero cross-slope corrections, strict refitting gains,
and noncommuting complete operators for which the adjoint-null condition
fails. The optional ordered inverse-reader repair (19) is checked in
these bounded-inverse fixtures as well.

Run from this directory after retrieving the seven manifest-named files
from their immutable paths and commits into the cache:

```sh
python3 -I -B verify_full_opposite_cut_refit.py \
  --source-cache /absolute/path/to/source-cache \
  --output full_opposite_cut_refit_receipt.json
```

The checker verifies each complete source byte count, SHA-256 and
Git-blob identity before the algebra. These finite checks support the
operator calculation. They are not a compact Wilson gauge quadrature,
a proof of the missing interacting upper bound, or new score credit.

[opposite]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7173d3e10f20a3a8eb6522084cb1901fc5aaf7cb/n1/research/openai_november_reproduction_20261201/ward_mass/WARD_OPPOSITE_CUT_QUOTIENT.md
[null]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/transverse_heavy_residual.md
[padding]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/44c5c6d2a17620f9c2dc56019b0b56c15bcdac04/n1/research/november_b08_ward_sign_20261202/temporal_source_transport/complete_temporal_source_padding.md
[mixed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/44c5c6d2a17620f9c2dc56019b0b56c15bcdac04/n1/research/november_b08_ward_sign_20261202/temporal_source_transport/complex_and_mixed_temporal_bounds.md

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md

[orientation]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/residual_gram_ward_orientation.md
