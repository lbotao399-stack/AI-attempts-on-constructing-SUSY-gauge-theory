# B08 P04: actual-source Ward zeros at fixed output coupling

**Result.** A conditional certificate for the original Wilson–Majorana
Ward zero that checks the signed derivative only where a zero can occur.
The complete-source error is controlled on the original mass interval;
the determinant and derivative need only be controlled on its certified
candidate set. The physical root is unique there, has a quantitative
Schur slope, and differs from the reference root by at most `e_P / d_0`.
No physical endpoint or interacting signed lower bound is asserted.

- Task: bounded supplier to `cliff40-16`, Issue #150; related #147 and #241.
- Route / frozen criterion: Wilson–Majorana / B08, unchanged.
- Main input: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
- PR #241 reference: `04194252743676671b7a84dc607601f5f37af3db`;
  an open conditional interface, not an accepted physical supplier.
- Branch: `shaoyang-susy-pro-20261201-p04`; target `main`.
- Human operator: Guo Shaoyang. AI: ChatGPT, GPT-6 Astra Pro.
- Existing Issue #150 and #120 owners and scientific files are preserved.

## What changes relative to the inputs

| Item | This packet |
|---|---|
| Ward matching | An explicit derivative of the transverse source residual, including the moving source basis. It supplies the exact quantity that a proposed scalar-coordinate match must bound. |
| Schur sign | Use the actual output coupling and original current marks. At a zero, no derivative of the two `c_i` channels or of the Ward denominator is required. |
| Root certificate | Replace a positive slope on the whole mass interval by a signed numerator derivative on **all** of the certified candidate set. |
| Determinant | May be conditioned only on that candidate set when the complete physical sources and history are independently admitted on the whole interval. |
| Same-regulator propagation | Root displacement `e_P/d_0`, exact parameter response along actual root families, and the original `N e_P/d_delta` physical-residual price. |
| Failed positivity route | An exact positive twelve-generator Majorana control has zero or negative fixed-output slope despite a positive fixed-bare-coupling slope. It is not a Wilson counterexample. |

The unnormalized Ward quotient, ordinary Schur identity, complete-source
transport, original two-to-four-field mass marks, and the original factor
`N` are **inherited**, not claimed as new results. The new certificate
combines those inputs with a smaller signed verification domain and
explicit source-error bounds. This is not a repetition of W6 shooting
and does not produce P02's endpoint signs.

## Files and evidence

- [proof.md](proof.md): actual-source identities, conditional theorem,
  same-regulator continuation, failed routes, and exact scope.
- [verify_p04.py](verify_p04.py) and [certificate.json](certificate.json):
  exact algebra and finite controls, not evaluation of the full Wilson integral.
- `check_tube_independent.py`: separate rational Sturm verification.
- `check_matrix_independent.py` and `check_grassmann_independent.py`:
  separate source-basis and exterior-algebra verification.
- [review.md](review.md), [receipt.md](receipt.md), [sources.json](sources.json):
  separately attributed scope reviews, actual commands, and immutable inputs.

Run from this directory, with Python and SymPy:

```sh
python3 -I -B verify_p04.py --check
python3 -I -B check_tube_independent.py
python3 -I -B check_matrix_independent.py
python3 -I -B check_grassmann_independent.py
```

## Exact remaining input

On one actual fixed-output-coupling family, supply: admitted histories
over the original mass interval; the true coupling derivatives; global
complete-source numerator error and original endpoint signs; and the
signed determinant/derivative margins on the entire certified candidate
set. Uniform source/locality bounds across cutoffs remain separate.
There is no score change, Lean declaration, or B08 completion claim.
