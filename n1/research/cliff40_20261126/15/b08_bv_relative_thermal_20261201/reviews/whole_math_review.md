# Distinct mathematical review of complete relative thermal control

1 December 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/negative_endpoint`. This is a distinct internal
AI mathematics review. It is not external human refereeing or formal
proof-assistant verification. I did not author the thermal, mixed-row,
joint-Gram, or threshold identities reviewed here. My separate canonical
source investigation supplied no endpoint and is not a premise of this
packet.

Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Scientific input: `a0d2b249f0bc2a78b6a6118509a11c04936bf430`.
The separately imported positive-endpoint theorem is pinned to PR207
at `375d6163f41b28920b69e719b300b5aaa38eb3a5`.

**Decision: accept the bounded mathematical statements in the six
frozen files below.** The uniform finite thermal inequalities, the
complete coefficient identities, their stated conditional relative
comparisons, and the positive-endpoint rates follow with the stated
inputs. This decision supplies no physical source-alignment estimate,
endpoint sign, admissible mass sequence, or completion credit.

## 1. Frozen evidence

Paths in this table are relative to the packet directory.

| File | SHA256 |
|---|---|
| `thermal/complete_midpoint_thermal_control.md` | `da2346d920b27d7c53309dea82f7f1d5213098b7f944e21951999fdb441679ea` |
| `thermal/verify_complete_midpoint_thermal_control.py` | `3ada9c5f8e0ed9f8445693263a698d7be9802587a21c1f3116ce3bf17bb78e7b` |
| `thermal/midpoint_thermal_receipt.json` | `ac7f197356cac37750b9e380938659930384c2fb76dc58f6e3694e3adfc2d853` |
| `joint/complete_joint_gram_midpoint_control.md` | `f315fdbe249e3799a8ea7c8faca27c1495e27fe70c6dae79f60d930ea4b08b7f` |
| `joint/verify_complete_joint_gram_midpoint_control.py` | `7e6bb49e3ed0fd8bfe9c413c49394486931eb84f322d1ae4c0c5291a693e6403` |
| `joint/joint_gram_midpoint_receipt.json` | `e8a3057515d775ebae089687e26a2ee17b9cf5fc7115c169c880be37cd15980e` |

I read both complete manuscripts and both complete verifier programs,
rederived the claims below, and compared the inherited source formulas
with the [complete thermal Gram proof][old-thermal], the [full numerator
margin][numerator], and the [full determinant margin][determinant].
I separately reopened the [pinned positive-endpoint frequency
theorem][frequency], Git blob
`0e6c01af56ea637713bdfce288f4a05deabc1744`, and checked how its physical
rate, centered-slope, and all-field inverse statements enter the new
proof. This review does not replace that imported theorem by a finite
spectral example.

The final joint manuscript adds the explicit attribution of the
numerator-reference and threshold sharpening to `/root/relative_source`.
The entire joint-Gram and determinant-reference calculations remain
attributed to `/root/mass_topology`. The thermal manuscript attributes
its mixed-row sharpening to `/root/relative_source`. Neither contributor
is presented as the independent mathematical reviewer of that work.

## 2. Complete midpoint and mixed-row calculation

The original period and separation remain `3 | N`, `N >= 36`,
`t = N/3`. In the ordinary midpoint current, the unequal-gap factor is
exactly one when `N` is even and exactly `cosh(E_rs/2)` when `N` is odd.
The ordered equal-eigenvalue contribution remains in the ordinary
current and electric norms. It is absent from centered derivatives
because its original weight has derivative zero; no value of `coth`
is assigned to that contribution.

For every positive gap, direct cancellation of the full folded weights
gives the two kernels

\[
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)},
\qquad
\sinh E_{rs}\exp(-tE_{rs}/2).
\]

The first is strictly less than `2/t`, because `sinh(E)/E` is strictly
increasing and `t/2 > 1`. Its ratio to the midpoint factor tends to
`2/t` as the positive gap decreases to zero, at either parity. This
establishes the claimed sharp scalar constant, without requiring a
positive lower spectral gap. The identity

\[
\sinh E_{rs}\exp(-tE_{rs}/2)
=\frac{\sinh E_{rs}}{2\sinh(tE_{rs}/2)}
  [1-\exp(-tE_{rs})]
\]

proves the strict first-moment bound by `1/t`. Independent
differentiation gives the stated maximizing gaps

\[
\frac12\log\frac{t+2}{t-2}
\quad(N\text{ even}),
\qquad
\log\frac{t+1}{t-1}
\quad(N\text{ odd}).
\]

Substitution reproduces both constants in the thermal manuscript's
equation (6). In the odd case the midpoint denominator is retained:
the ratio is exactly the difference of exponentials in its equation
(8). The stationary points are global maxima because the ratios
vanish at both endpoints and have one derivative sign change.

Positive partial sums and the inherited finite trace bounds justify
the complete spectral sums. Strictness for the current follows from
`G_+ > 0`; the separate electric or magnetic estimate correctly allows
non-strictness when that source has no positive-gap norm.

For the mixed electric row, the same nonnegative first-moment weight
must be used on both complete columns before Cauchy–Schwarz. This gives
the square root of the two ordinary midpoint norms divided by `t`, as
in equation (11). No electric row is discarded when the corresponding
full-current row vanishes. The action of `gamma_0` preserves the whole
spinor norm. The calculation does not identify the coherent adjunction
of a gamma-multiplied mark with that of its unmodified source.

I checked the signs and factors in both product errors, equations
(12) and (13), directly from the unchanged definitions of `P` and
`widehat delta`. Each product still has two separately integrated
histories. The proof does not identify their transition pairs or
common momenta. The normalization of the undivided errors is exactly
`(Z_N c_2(t))^2`.

## 3. Physical relative rates and the full slope margin

The physical rate conclusions are restricted to `m = 1/2592` on the
declared fixed running family. The pinned theorem yields the same
`N`th-root limit for `c_2(t)`, `G_+`, and each of the two positive
original differentiated current combinations. Their product is
exactly

\[
[-\partial_0^c(c_2+c_1)]
[-\partial_0^c(c_2-c_1)]
=G_+^2-(\partial_0^c c_1)^2.
\]

Consequently the margin has root limit `(2592/2593)^(2/3)`.
This step is essential: subtracting two quantities with the same
limiting rate would not prove a lower rate for their difference.
The new proof instead uses two positive factors and their inherited
centered-slope bounds.

The midpoint estimates use the all-field inverse bound at each fixed
rate below `log(2593/2592)`, followed by the cutoff limit and then the
limit of that rate. The source/sink norm product in the spatially
averaged/summed representation is the required uniform input.
No frequency-slope theorem at the temporal midpoint is presumed.
The centered mixed derivative is bounded through its two original
neighboring-time correlators. This verifies equation (17).

Combining the midpoint upper root `(2592/2593)^(1/2)` with the actual
current root `(2592/2593)^(1/3)` gives the stated relative upper root
`(2592/2593)^(1/6)`. Using the full positive margin above gives the
same upper root in equation (18). Both mixed-row midpoint factors
have the midpoint upper rate, so the stronger mixed-row relative
rate is also `1/6` in this exponent. Both independent-history product
errors have the same relative upper root after their original
normalization. The proofs cover every sufficiently large admitted
period, including both parities, and do not select a compatible-cube
subsequence.

These limiting statements follow from the analytic proof and the
pinned physical input. The finite arrays do not establish them.

## 4. Joint coefficient matrix and thresholds

I multiplied the two complete coefficient matrices before estimating
any contraction. This reproduces the signed off-diagonal cancellation
and the rank-one correction in the joint manuscript's equation (4).
That identity is valid throughout the stated finite signed cap.

The positive-definite baseline and its relative comparisons require
the expressly stated hypothesis `G_+ > |partial_0^c c_1|`. Under that
hypothesis, its determinant is exactly

\[
[G_+^2-(\partial_0^c c_1)^2]W^2>0.
\]

The subtraction in equation (6) leaves the displayed nonnegative
diagonal matrix. It proves the multiplicative upper comparison without
an inverse of the physical transfer or a change of source. The first
diagonal entry attains this comparison, so decreasing the scalar
factor would violate that entry. This establishes the claimed optimal
factor for the two complete coefficient columns. The proof does not
assert positive definiteness of the baseline at every mass or in the
finite prefix.

For the positive numerator reference, direct subtraction of
`G_+^2-(partial_0^c c_1)^2` gives `G_+` times the first-moment excess
plus `partial_0^c c_1` times its gamma-zero deviation. The deviation is
bounded by that same first-moment excess. Strict slope and the exact
inequality between twice the first excess and the second excess prove
both strict bounds in equation (13). Squaring these bounds and dividing
by the exact first coefficient norm yields the reciprocal and direct
factors in equations (14) and (15). Thus the threshold comparisons use
the exact coefficient denominator and the full current margin.

I also checked both synchronized determinant signs in equation (16).
The difference from
`(c_2 +/- c_1)(G_+ +/- partial_0^c c_1)/2` is precisely the displayed
sum of the gamma-zero deviation and first-moment excess. The inequality
`|c_1| <= c_2` gives equation (17) without changing either source
orientation. Both positive factors in the endpoint denominator have
the inherited current root, which proves equation (18)'s relative
rate. These are comparisons of complete references. They do not
evaluate the signed physical remainder added to those references.

## 5. Independent exact replays

From the repository root I executed the following read-only verifier
commands through wrappers that captured stdout, checked empty stderr,
and compared stdout bytes directly with the frozen receipts:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_relative_thermal_20261201/thermal/verify_complete_midpoint_thermal_control.py
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_relative_thermal_20261201/joint/verify_complete_joint_gram_midpoint_control.py
```

| Replay | Exit code | Primary exact groups | Periods | Receipt comparison |
|---|---:|---:|---|---|
| Thermal | 0 | 2 | 36, 39, 42, 45 | Byte-identical stdout |
| Joint | 0 | 2 | 36, 39, 42, 45 | Byte-identical stdout |

The six SHA256 values in section 1 were independently recomputed and
matched the final handoff. No receipt-writing option was supplied.

The thermal checks include the exact scalar cancellation, parity
constants, actual centered differences of the finite arc formulas,
all four complex spinor outputs, complete electric norm, both product
identities, and independent histories with different common momenta.
The joint checks include the symbolic matrix and threshold identities,
both determinant references, full residual norms, exact threshold
saturation by auxiliary residuals, and a negative numerator when that
auxiliary residual is enlarged. The retained reverse arcs, ordinary
zero-gap contributions, independent off-diagonal histories, and signed
cross term have explicit omission controls.

The arrays are finite algebra fixtures after folding. They do not
construct a physical transfer spectrum, certify a canonical source law
from arbitrary arrays, evaluate the original Haar/Pfaffian integral,
or prove the asymptotic estimates by sampling. Their use and receipts
state this boundary correctly.

## 6. Remaining acceptance

The packet retains all original fields, source terms, clover leaves,
canonical density factors, coherent orders, Wilson and cubic contacts,
Pfaffian coefficients, singular charts, thermal orientations, and
independent physical integrations. It does not replace a physical
source by its reference expression or restrict the spinor output.

The missing estimate remains the complete physical residual below
the sufficient same-mass threshold, or another complete proof of the
required signed source contraction. The improved thermal precision
does not supply that estimate. No negative endpoint, common-family
paired sign supplier, finite-prefix physical tuning, or sequence of
regular masses with `N |P / widehat delta|` tending to zero follows
from these results. No output-coupling constraint is solved.

The accepted mathematical scope therefore carries **zero new
completion credit**. The reviewed Wilson value remains `1011/25`,
and the original B08.3 acceptance is unchanged.

[old-thermal]: ../../b08_bv_exchange_20261201/conditional/complete_thermal_gram_remainder.md
[numerator]: ../../b08_bv_current_bridge_20261201/signed/full_spinor_endpoint_margin.md
[determinant]: ../../b08_bv_current_bridge_20261201/signed/full_spinor_determinant_margin.md
[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
