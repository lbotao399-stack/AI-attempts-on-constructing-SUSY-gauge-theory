# Independent review of the connected far-determinant estimate

Reviewer: ChatGPT, GPT-6 Astra Pro, `body_soul` agent.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `determinant_rep` agent.
Human operator: Li Botao. Date: 25 November 2026.
Internal AI research. The reviewer did not author the reviewed theorem or verifier.

## Exact reviewed artifacts

| Artifact | SHA256 |
|---|---|
| `connected_far_determinant.md` | `f5cc09eed16fd51ddfd501ac4ee2f04a41b09dc05eb612e5f83dac8aa2c86545` |
| `verify_connected_far.py` | `8a4fa4f9d51be69486fe70fa93ff28faa7164b3e055d53121b8a7c175c532f92` |
| `certificate.json` | `b6f1ee4ebde2fd9d1e0395a4c00c087627f6bb020578d77540bffbbeb7ce3aff` |

The input recovery notes are pinned to
`17afe8b9a789252b287ff4faab11af546ad16052`. The October definitions were
checked directly in the public checkout
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`:

- `YM/Lattice/Support.lean`: `covers`, `coverNumber`, and `Nonwrapping`.
- `YM/RG/Masks.lean`: `BudgetPoint.dirBound`, `Regular`, and `supBounds`.
- `YM/RG/Activities.lean`: `IsAffineDirection`, `logHessian`,
  `RegularFamily`, `Moves`, and `EBound`.
- `YM/Gauge/Colors.lean` and `YM/Gauge/Curvature.lean`: the physical
  color metric, actual curvature projection, and `leading_curvature`.
- `YM/AnalyticBridge/VERIFIED_RESET_STEP/Affine.lean`: `gradient_agrees`,
  `hessian_curl`, the wedge directions, and their curl normalization.
- `YM/Next/FOUNDATIONS/SU2.lean`: the defining representation of `SU(2)`.

## Verdict

**PASS for the bare, single-substep Gaussian far regular-localization
estimate, at the volume/radius and entry conditions stated in the note.**
The proof does not establish full October `Rep` membership. In particular,
the actual symmetry maps, the permitted quadratic/coupling matching, the
forced-family estimate, the interaction/source contribution, and later-step
operator closure remain unproved. This bounded result does not authorize a
milestone or score increase on its own.

## Mathematical checks

### The logarithm and complex bound

The one-step hypotheses give `Re M >= I/108`, `||M||<10`, and
`M^dagger = gamma_5 M gamma_5`. The reviewed independent Majorana reality
lemma fixes the real orientation `Pf(CM)/Pf(C)>0` on this accretive class.
Therefore `F=log(Pf(CM)/Pf(C))` has the indicated real branch and equals
one half of the trace logarithm. The factor `6V log(10800)` is correct for
twelve Majorana coordinates per fine site. The canonical block's
`-6V_c log(3)` stays a separate, retained vacuum term.

The perturbation estimate uses the four-link maximum length of a centered
raw-block path. Its two factors give degree eight, so the coefficient is
exactly `8+255=263`. At the stated radius the perturbation is `1/432`.
The contraction calculation is

```text
2/(10800*108) - 100/10800^2 = 1/1166400,
1 - 1/2332800 + 1/(10800*432) = 1 - 1/4665600.
```

The multiplicative complex chart controls both forward and inverse links.
Its bound is on the actual holomorphic germ, not only on compact fields.
The proof does not use an unproved positive physical determinant or invert
the physical `D_W`.

### Local supports and grouped trace powers

The elementary propagation distance is one **cell**, while October's
support price uses **fine-site** balls. This distinction is handled
correctly. A box has at most `(2s)^4` cells, hence at most `(6s)^4` fine
sites and rank at most `12(6s)^4`. Its full `s`-cell collar lies in a native
ball of radius `6s`; this includes the links in the internal `Q` paths.

An interval of length at least `s` cannot be crossed and then exited in
`s` elementary cell steps. Thus each grouped factor has at most `3^4=81`
possible next boxes. Adjacent box centers are separated by at most `6s`,
so their covering `B`-balls intersect. The union of the full collars along
a word has a connected cover with at most `n+1` balls and root distance
at most `6s(n+1)`. The proof prices these full collars, not just their
endpoints or a disconnected set of balls.

Every exponent above `s` is uniquely `ns+ell`, with `1<=ell<=s`.
The denominator `1/(ns+ell)` is retained in every word. Pairing a word
with its reversal produces a real compact-domain function and a
holomorphic extension: gamma-five hermiticity identifies the reversed
word with the conjugate on the real domain. Completeness of the spatial
projections gives the exact original trace series after summing. There
is no replacement by `log(1-T^s)/s`.

The trace bound uses the rank of the root projection and the norm of the
**whole** grouped factors before a word expansion. The resulting count
`81^n` and price `exp(kappa(n+1))` lead to
`a_B=81 exp(kappa) rho^s` and the logarithmic rooted bound in equation (16).
No factor of the total volume enters that rooted estimate.

### Exact affine-Hessian subtraction

The actual October condition concerns only affine directions on
nonwrapping supports. It does not require the full Hessian to vanish.
The proof uses this condition literally.

At the flat field, constant gauge conjugation makes the first derivative
an invariant linear functional on copies of the adjoint color space.
There is no such nonzero functional for `SU(2)`. The first derivative is
therefore zero. Differentiating the gauge-invariance identity then makes
the flat Hessian vanish whenever one argument is a gauge gradient.

The displayed site polynomial has difference
`a_mu + sum_nu S_(mu,nu) x_nu` on each relevant edge when `S` is symmetric.
The anchored nonwrapping condition supplies a consistent lift on those
edges. Hence every affine direction reduces, for this Hessian, to its
six constant plaquette curls. This agrees with the checked upstream
`gradient_agrees`, wedge, and `hessian_curl` arguments.

Constant conjugations make the remaining color bilinear form a multiple
of the given color inner product. Hessian symmetry supplies the symmetric
matrix of plaquette-type coefficients. The existing October curvature
has first derivative exactly equal to the curl, with its printed
normalization. The root plaquettes lie inside the existing root collar.
Consequently the curvature-square expression subtracts exactly the
affine Hessian without adding a large filled support. Vacuum and quadratic
pieces remain explicit. Wrapping words are retained and are correctly
exempted from the affine-Hessian clause.

### Derivative constants and the allowance

The final revision states the needed norm conversion in the inherited
defining representation:

```text
-tr(XY)/2 is the physical color metric,
||colorMat(A)||_op = |A|,
||ad A||_op = 2 |A|.
```

Thus Cauchy radii `s_0/(2k alpha_i)` do fit the complex chart. The resulting
factor is `(2k/s_0)^k`. At two affine arguments this gives the coefficient
`16/s_0^2`. Four-link plaquette differentiation and the product rule give
the stated curvature-square constant
`(1/2)*36*16*4=1152`. The direction bound on the root plaquettes and
`p=(q+1)r+2` dominate all derivative orders through `r`.

The rooted summation uses the exact inequalities
`(n+1)^p/n <= 2^p n^(p-1)` and
`sum n^(p-1) a^n <= (p-1)! a/(1-a)^p`. Applying `a_B<=1/2` and
`12*81=972` yields equation (25), including its power of two and `2kappa`.
The final elementary lower bound is quadratic in `x=log(hat beta)` and
therefore supplies a finite, explicit sufficient entry requirement.
The note correctly does not assert that a previously fixed calendar
already satisfies it.

Three precision additions were requested and incorporated before this
verdict: the physical-to-adjoint norm conversion, the reason for the
vanishing first derivative, and the pinned upstream curvature/affine
lemmas. No unresolved error was found in the bounded claims above.

## Independent exact replay

The reviewer read the complete verifier and ran a fresh Python process
with `-I -B`. It exited with status zero and printed

```json
{"geometry_partitions":262,"grouped_coefficients":180,"matrix_words":2700,"status":"PASS","wrong_log_identity_rejected":true}
```

The separate replay certificate is byte-for-byte equal to the pinned
author certificate. These checks cover rational finite matrix words,
grouped coefficients and their denominators, conjugation invariance,
rooted bounds, complete collars on integer periodic partitions, and exact
constant identities. The matrices are auxiliary exact examples. The
analytic proof, including its affine-Hessian argument, is not inferred
from those finite examples.

## First missing estimate

For the actual body, the remaining local factor
`log <exp(-W_k)>_(M_k)` requires its own connected, volume-independent
bound. Global coefficient smallness cannot be substituted for that local
bound. The retained/original source hierarchy must be transported with
it. On the purely bosonic representation side, actual `Moves`, the allowed
quadratic matching, and the masked forced complement remain necessary
before the far regular supplier can become a complete October `Rep`.
