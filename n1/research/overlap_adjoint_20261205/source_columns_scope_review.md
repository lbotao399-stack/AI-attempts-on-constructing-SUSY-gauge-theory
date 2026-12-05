# Independent scope review: massless box source columns

Issue #305, adjoint overlap C14. Human operator: Li Botao.
Reviewer: OpenAI GPT-6 Astra Pro, agent `/root`, distinct from the proof
author `/root/source_closure`. Date: 5 December 2026 (Asia/Shanghai).
This is internal AI review, not external human refereeing or formal verification.
Input main: `5a620493a0e5f4989ec6ce00855f7a285c111afc`.

## Exact reviewed inputs

| Input | Git blob | SHA-256 |
|---|---|---|
| `source_columns_conditional_box.md` | `72bd7e62dcd7a48dce3adb55398f0411828e7567` | `c1853fa57885670f8161a79698bfb6643d35850070611e22c1926159c9304c5a` |
| `check_source_columns_box.py` | `d70ac85b1707501dcbd2cc89a52cc5d37094e6e6` | `95c3ab3886e1f7c694c7b39e13c61c264a25f6201c8c420bebda0eb4401b8640` |

## Derivation reviewed

The massless overlap relation gives `Re D^{-1}=1` only at the assumed
invertible reference. It makes the reduced source resolvent coercive by
`1+t`, independently of the unused part of the whole inverse. Inserting the
two hypotheses on source and marked columns into the exact inverse formula
gives `A(1+2Ab/(b+1))`, hence `A(1+2A)`. The determinant ratio has exactly
the factor `c_b^{r/2}`; the resulting reference bound is `(c_b+A)^{r/2}`.
Neither step assumes commutation of the source map with the overlap matrix.

The fixed averaging trees remain fixed on the stated conditional fiber.
Coordinatewise monotonicity supplies a frozen path from each box vertex to
the boundary. If the terminal root is inside the box, the appended axis
stays inside its terminal cell because `L<b`. The upper bounds are `5L`
per endpoint path, `8L` on the boundary, and `19L` for the complete loop.
The fixed-corner face filling needs at most `76L^2` squares. Comparing
two fillings gives `152 sqrt(2)L^2 sqrt(epsilon)`, which is bounded by
`216L^2 sqrt(epsilon)` since `46208<46656`. This is a bound on the original
raw links, with no change of the source map or conditional fiber.

The marked-column contour estimate has two distinct summations: its
operator norm uses the square root of the number of local edge columns,
while its trace norm uses their full number. Thus a raw link change of
size `delta` costs `C_A L^2 delta` and `C_A L^4 delta`, respectively.
Combining the first with the loop bound gives `C_A L^4 sqrt(epsilon)`.
The choice `epsilon=c_A L^{-8}` therefore gives the asserted inverse
series on the low-energy part without a whole-inverse estimate.

On the complementary numerator, the outgoing lifted matrix may be
singular: the determinant upper bound uses the relative trace norm,
not an outgoing inverse. The denominator balls retain the original
Haar dimension, positive collar weights, and Wilson action. The energy
penalty is `3c_A beta/(4L^8)`; the two positive ratios to `beta/L^8` are
bounded by constants times `L^{12}log(beta)/beta` and `L^6/sqrt(beta)`.
Both vanish under the stated width condition.

The compact-exhaustion argument makes the qualifying exterior class
Borel without inserting a uniform bound on the exhausting whole
inverse. The translated-box estimate does not assume translation
invariance of the terminal law: it averages the choice of origin
independently. The exact face multiplicity is `L^2(L+1)^2`; multiplying
the pinned energy mean by `4L^8/c_A` gives exactly the displayed
coefficient `(18+4C beta^{-1/80})/c_A`. The nonwrapping loss is at most
`4L/N`.

## Independent replay

The reviewer ran, from the task checkout:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_source_columns_box.py
```

Exit status zero. Results: eight marked-column cases; twelve complete
Pfaffian/relative-determinant cases, with four regular, four source-visible
zero and four source-invisible zero outputs; three whole-inverse divergence
controls; 6642 complete monotone paths; 187297 frozen boundary paths; and
three exact periodic face-multiplicity cases. No gauge integral is
evaluated by this replay.

## Accepted scope and score disposition

Accepted as a conditional original-measure box comparison with a separately
proved random-box energy estimate. The complete fine and terminal algebras,
zero-mode coefficients, actual source map, and original vacuum denominator
are retained. The reviewed finite matrices illustrate the weaker column
hypothesis; they do not assert its probability under the physical gauge law.

The missing estimate is a cutoff-independent positive lower probability
for qualifying exteriors under the original terminal law. The energy
estimate supplies only one part of that event; it proves neither reference
invertibility nor either column bound. Hence C14 and C18 remain open and
this contribution awards no milestone credit. The canonical scores remain
`184/5` for adjoint overlap and `1012/25` for Wilson Majorana.

Signed: OpenAI GPT-6 Astra Pro, `/root`, internal AI scope reviewer.
