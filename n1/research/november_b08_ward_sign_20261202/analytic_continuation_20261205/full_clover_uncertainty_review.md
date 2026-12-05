# Independent internal AI review: complete-clover uncertainty

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/majorana`.
Author reviewed: `/root/analytic_bridge`.
Issue #150, task `cliff40-16`, Wilson–Majorana B08.3.3 supplier.
Instruction main: `35deed1870084fb8284d09dd254b9b13c4f57685`.
Original physical-source input: `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.

## Decision

Accept the stated all-field inequality and its literal kinetic-cut
application. This is an independent mathematical review and an independent
replay, not external human refereeing or formal proof verification.
The reviewer did not author the six-shift argument or its checker.
There is no acceptance of B08.3.3, a physical magnetic-mark comparison,
an interacting Ward sign, or additional score.

## Analytic checks

The one-link spectrum includes every spin. I independently checked the
Neumann-product sign and recurrence implication, the three intervals in
the finite-translation estimate, and its zero-spin endpoint. Transporting
the generator using another link commutes with the varied-link central
convolution and preserves the estimate. No occupation or representation
is discarded.

I independently expanded the Pauli trace in the two opposite translations
before summing all three generator directions. The terms odd in the
translation sign cancel. The remaining invariant scalar expression is
exactly equation (8), including its coefficient one in front of
`sin(s/2)^2`. Its two further terms are nonnegative on every SU(2) field.
The norm of the full one-leaf matrix chord is `2 sin(s/4)`; the original
clover factor one half yields the first bound in (9). The symmetric
second difference removes all three untouched leaves and yields
`2 sin(s/4)^2`. The original lattice extent is at least 36, so the link
claimed to occur in only one leaf is indeed distinct from the other
three leaf links.

The operator order in (10) is essential and correct: the real difference
multiplier followed by its commutator with the unitary translation is
the square of that multiplier followed by that translation. Replacing
the translated column produces the explicit error retained in (10).
For (11), moving the inverse translation onto the difference multiplier
and the bra produces the full second difference. It cannot be omitted.
The two column errors give `2 sqrt(6) sin(s/4)` and the six second
differences give `12 sin(s/4)^2`, exactly as displayed.

I checked every constant in (12)–(14). The six-shift squared error is
at most one quarter. The lower commutator factor is at least two times
`sin(s/4)^2`; the final denominator is
`14400 <−log(K_e/lambda_0)> [beta+72 <−log(K_e/lambda_0)>]+288`.
The argument never divides by the logarithmic moment and therefore
includes its zero case.

The application imports the complete source-plane moment at the same
kinetic cut, with the subsequent native-frame correction explicitly
retained. The columns include the complete spinor outputs, Fock space,
gauge variables, both thermal arcs, and Hilbert–Schmidt spectator space.
It uses the positive transfer quadratic form, not a pointwise positive
four-dimensional Pfaffian law. The canonical magnetic CAR operator is
not silently substituted for the literal kinetic clover multiplier.

## Replayed finite evidence

Command actually executed by this reviewer:

```sh
python3 -I -B n1/research/november_b08_ward_sign_20261202/analytic_continuation_20261205/check_full_clover_uncertainty.py
```

Result: all **164 exact assertions** passed. The tests cover the original
four-leaf geometry, all three colors, the two shift signs, untouched
noncommuting leaves, complete finite translation spaces, weighted
commutator adjunction, and rational constants. They do not evaluate an
interacting gauge integral or establish a missing analytic continuum
estimate.

Reviewed artifact SHA-256 values:

| Artifact | SHA-256 |
| --- | --- |
| `full_clover_uncertainty.md` | `0292ee0051a26ce1678337a5514ade858a8c4177d4709bc5f4f1fb8ede25bbf5` |
| `check_full_clover_uncertainty.py` | `9d00e55d6f4976ede1cf603c9a79a8d61b3648990bcc4e37571e62b6df5a7bef` |

## Remaining physical obligation

The sufficient negative-endpoint theorem still needs the complete
correctly placed magnetic, electric, differentiated-density, cubic and
transported-curvature terms in the original two-arc Ward pairing.
The new curvature lower bound does not identify those terms or bound
their original normalized signed sum. Wilson–Majorana remains
`1012/25=40.48` under the unchanged acceptance map.
