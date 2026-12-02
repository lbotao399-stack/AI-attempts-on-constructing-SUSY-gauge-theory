# Exact compact test of the signed propagated-current bound

2 December 2026. Task `cliff40-16`, Issue 150, PR292, Wilson–Majorana
B08.3.3. Human operator: Li Botao. Author: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root`. The new signed bound is authored separately
by `/root/signed_pairing`; the independent review of this compact
application is by `/root/signed_slope_bridge`.
Scientific base: `cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a`.

**Result.** The complete compact ordered leading coefficient satisfies
the new signed propagated-current criterion at both tested periods,
36 and 96, with the original Ward clock and weight fixed. At 96 its
upper certificate is strictly smaller than the preceding positive-weight
opposite-cut Cauchy certificate. At 36 the new certificate proves the
compact sign but is larger than the preceding certificate. Both outcomes
are retained. These are two finite reference tests, not an interacting
theorem at `beta=4 log N` or an all-period extension.

## 1. Complete moment calculation

The full compact leading coefficients and their normalization are those
of [the initial compact bound][compact], evaluated by its pinned
[complete moment verifier][moments]. The arithmetic is the pinned
[exact thermal interval implementation][intervals]. The adjacent manifest
binds all three files by immutable commit, byte length, SHA256 and Git
blob. The shared positive normalization of the original current readers
cancels in the ratios below.

The new evaluator retains every one of the `N^3` spatial modes, both
fermion thermal orientations, both photon thermal orientations, both
original scalar readouts of the full four-output spinor, and the complete
compact zero-mode electric and magnetic contributions. The electric–magnetic
mixed entry remains in every square. Grouping equal spatial momenta uses
their exact permutation and sign multiplicities; it removes no mode.

At each of the three cuts the original seven moments are supplemented by
the third and fourth centered current moments, second and third
electric/full mixed moments, and the second centered electric, magnetic
and mixed moments. The derivative is the exact original centered
multiplier, not a continuous-time derivative.

The source in the signed theorem is the entire heavy residual, so its
derivative is exactly

\[
\partial_0^c\!\left[
 \partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B)\right]
=(\partial_0^c)^2\chi
 +\frac34\gamma_0\partial_0^c(\chi^E-\chi^B).
\tag{1}
\]

Its complete squared norm is evaluated before any bound:

\[
\begin{aligned}
&\left\|(\partial_0^c)^2\chi
 +\frac34\gamma_0\partial_0^c(\chi^E-\chi^B)\right\|_s^2\\
&=\left\|(\partial_0^c)^2\chi\right\|_s^2
 +\frac32\operatorname{Re}\left\langle
   (\partial_0^c)^2\chi,
   \gamma_0\partial_0^c(\chi^E-\chi^B)\right\rangle_s\\
&\quad+\frac9{16}
 \left\|\partial_0^c(\chi^E-\chi^B)\right\|_s^2.
\end{aligned}
\tag{2}
\]

The last line includes the negative twice-real electric–magnetic cross
term. The two complete derivative-current overlaps are evaluated directly,
with an identity or gamma-zero readout. These give the exact scalar fit
and both nonnegative remainder budgets in equations (15)–(17) of
[the signed propagated-current theorem](signed_propagated_current_bound.md).

The original weight remains

\[
G_+(t)I+(\partial_0^cc_1(t))\gamma_0,
\qquad t=N/3.
\tag{3}
\]

The propagated reader is this full matrix applied to the original
current at the opposite reader cut. Its ordinary squared norm is
computed with the full matrix square. No norm of an additional even
source is substituted for the original odd current.

## 2. Exact finite certificates

Every entry in the following tables is a closed interval divided by
`10^12`. The normalization is the original weighted derivative squared
norm at `t`, which is strictly positive in these two compact cases.
The general signed theorem does not require that positivity.

| N | Original t | Reader norm cut | Differentiated residual norm cut |
|---:|---:|---:|---:|
| 36 | 12 | 11 | 13 |
| 96 | 32 | 28 | 36 |

| N | Retained signed center | Remaining Cauchy term |
|---:|---|---|
| 36 | [615550258161, 615550258162] | [21492262023, 21492262024] |
| 96 | [261105907518, 261105907523] | [31319404882, 31637154159] |

| N | Signed upper certificate | Actual unchanged pairing |
|---:|---|---|
| 36 | [637042520184, 637042520185] | [597351107547, 597351107548] |
| 96 | [292425312400, 292743061682] | [291928526548, 291928526549] |

In both cases the exact lower certificate obtained by subtracting the
remaining Cauchy term also lies below the actual unchanged pairing.
The upper bounds give the following enclosures for the resulting upper
certificate on `P/Z_N^2`, divided by the same original derivative form:

| N | Upper numerator certificate |
|---:|---|
| 36 | [−241971653211, −241971653210] / 10^12 |
| 96 | [−471716458400, −471504625545] / 10^12 |

They are strictly negative. Direct evaluation of the original pairing
is a separate check of the signed center and the subtraction signs;
it is not substituted into the upper-bound calculation.

## 3. Exact comparison with the preceding certificate

The checker also evaluates the full positive-weight opposite-cut scalar
refit from [the preceding calculation][previous], retaining all mixed
entries. Its normalized squared Cauchy product is in

\[
\begin{cases}
[380225993217,380225993218]/10^{12},&N=36,\\
[95548128558,95548128563]/10^{12},&N=96.
\end{cases}
\tag{4}
\]

At 96, the new normalized signed upper certificate is less than
`293/1000`. The earlier normalized upper certificate is greater than
`309/1000`, since

\[
\left(\frac{309}{1000}\right)^2
=\frac{95481000000}{10^{12}}
<\frac{95548128558}{10^{12}}.
\tag{5}
\]

Therefore the improvement in that upper certificate is strictly greater
than

\[
\frac{309-293}{1000}=\frac2{125}.
\tag{6}
\]

At 36, the checker instead verifies that the square of the new normalized
upper certificate is strictly greater than the previous squared product
in (4). The signed method is useful without a positive Ward matrix, but
it is not universally stronger than that earlier positive-weight bound.

## 4. Verification and physical scope

The interval arithmetic uses exact outward dyadic rational endpoints at
176 bits, a rational Machin bound for pi, signed Taylor enclosures for
sines, integer-square-root enclosures, and exact integer thermal powers.
Every displayed decimal enclosure denotes integers over `10^12`.
The finite mode counts are `46656` and `884736` per cut; each test has
three distinct cuts and four thermal orientations. Source files and the
verifier itself are hash-bound in `compact_signed_receipt.json`.

Run:

```sh
python3 -I -B verify_compact_signed_current.py \
  --source-cache /absolute/path/to/source-cache \
  --output compact_signed_receipt.json
```

These certificates establish the stated complete compact comparisons
only. The interacting differentiated residual still requires its own
signed current-relative estimate at `m=-1/2, beta=4 log N`. No original
interacting gauge quadrature, continuum limit, or new B08 credit is
claimed. The full physical target remains the original numerator sign
at every prescribed cutoff.

[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/initial_transverse_clock/compact_initial_transverse_bound.md
[moments]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/initial_transverse_clock/verify_compact_initial_transverse.py
[intervals]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/verify_wide_negative_thermal.py
[previous]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c10364a0abfb281db807ac599dd32e61ef0a7814/n1/research/november_b08_ward_sign_20261202/opposite_cut_refit/compact_opposite_cut_test.md
