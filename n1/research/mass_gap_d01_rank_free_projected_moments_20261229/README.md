# Projected overlap moments at unrestricted rank

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/401ff31e12cc2f579e0b2ba52b2d1dea205c90a4).
[Projected moment criterion](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-arbitrary-sharp-composite-residual-projected-moment-criterion-dec29.md)
from [PR 1502](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1502).
The new results below are conditional on the indicated spatial
inequalities. No grade change.

## Result

For the fitted massless adjoint half-overlap, the first
new four-slot inputs of the projected moment criterion
are a two-pair unmarked moment and a three-pair marked
moment. [Sharp §1](sharp.md) gives both at once, and
their fixed-order extensions, under an explicit spatial
hypothesis. [Sharp §3](sharp.md) also pays the absolute
comparison error with arbitrary sharp masks on the
**entire spectrum**, including high spectators.

The test uses two physical windows. Orient the signs so
the changing row is plus. Each unit vector of the target
plus space and of the wider minus space must keep a
specified fraction of its norm away from every allowed
union of balls. The outer width must be large relative
to the target width and the fraction. See
[Blocks §1](blocks.md) for the constants and order of
limits. Arbitrarily many positive heights, intervening
bands, whole ties and exact kernels are allowed. No
lower bound on a positive height is used. The result
is on the event satisfying the test. Controlling the
remaining original source weight is open.

## Proof guide

1. [Blocks §§2–5](blocks.md) estimates the separated
   tensor with two extra ordinary arguments from below.
   Each old tuple gets a new row annihilating all old
   incidences. A common sign choice across trial columns
   controls the matching spatial blocks with no cell
   count in the width ratio. At large rank this gives
   the factor needed to pay a high Hilbert–Schmidt norm.
2. [Sampling §§2–5](sampling.md) recovers the low tensor
   from separated tests. Localize the plus rows and
   handle the one uncontrolled minus direction contributed
   by the uncut discrepancy. The larger-order estimate
   absorbs growing rank in the high corrections. Projecting
   just one minus argument high then isolates the marked
   high incidence.
3. [Sharp](sharp.md) doubles the ordinary roster in the
   positive variation identity to control the whole
   projected paired trace by a tensor norm. It also
   proves the full marked variation directly and treats
   unit contacts. [Diagnostics](diagnostic.md) explains
   why looking at a particular eigenbasis is insufficient
   and gives unbounded-rank examples of the condition.

## Verification

Use the pinned Lean 4.19.0 and mathlib dependencies in
[the formal project](../mass_gap_formal_20261227/lakefile.toml).
With those dependencies built, run the following from
this directory.

```sh
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error -u verify.py
python3 -I -B -W error verify.py --finite-only --numerical
```

The verifier checks 16 immutable source inputs, stages a
fresh Lean build at trust zero, rejects unexpected reports
and repeats all public axiom reports in a common import.
The default finite tests use only the Python standard
library. The last command also uses NumPy.

| Lean files | Checked reductions |
| --- | --- |
| [Blocks](Blocks.lean), [Trim](Trim.lean), [OffDiagonal](OffDiagonal.lean) | Deterministic signs in a real Hilbert space, block energy, shift and dimension budget, off-diagonal gain |
| [Extension](Extension.lean), [Transfer](Transfer.lean) | Adding a pair, accumulating the gain and charging each matching, including one extra factor |
| [Slices](Slices.lean), [Exception](Exception.lean) | Prefix-dependent restricted sums and the single extra direction estimate |
| [Duplicate](Duplicate.lean) | Independent roster sums and the additional marked partner |

These are eight Lean modules with 27 public reports.
The physical applications, spectral identifications,
projection and exterior expansions are written proofs.
The reductions use the stated analytic and algebraic inputs.

- [Exterior](check_exterior.py) uses integer arithmetic for
  128 variation identities, 60 doubled rosters, 700 marked
  high decompositions and 25,632 ordinary height tuples.
- [Sampling](check_sampling.py) checks 240 sign averages,
  69,632 grid points, 54 one-direction tensors and 240
  threshold and price instances exactly.
- [Blocks](check_blocks.py) is numerical. It exercises
  360 complex frame compressions and five tied-space
  negative controls. Results for the two small-rank
  exceptions are described in [Diagnostics](diagnostic.md).
