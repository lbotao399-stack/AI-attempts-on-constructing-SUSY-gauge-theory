# Measuring the original low exterior without summing over the omitted modes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9f0bddde854b762ff16a49ac9c7af0e36d6ed69d).
[Critical collision input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22a23b717a4f72eef9d9e3f7983087f81140bb83/n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229/endpoint.md),
proof **22a23b717a4f72eef9d9e3f7983087f81140bb83**.

## Main result

Take the actual opposite-slot discrepancy of
[Mixed](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
on the common physical plateau. Put $q=a/\beta_N$. Suppose
$b\le C a$ with $q/b$ at most a fixed polynomial times a
fixed power of $Y$, where $\log Y=o(u)$. Then for every
fixed $\delta>0$, on the event
$$
          \operatorname{spec}|D|\cap(q a^{2+\delta},b)=\varnothing
$$
the signed-divisor integral of the **sum of absolute
coefficient norms** of the discrepancy is rapid. The
two heights are independently masked, including zero, on
the full original occupied ket. The event permits arbitrary
rank, arbitrary spacings inside the low group and localized
eigenvectors. The conclusion is [Comparison (1)](comparison.md).

This is a statement about the error in replacement. The
physical low word can survive. The estimate does not bound
how often the interval contains a height, or settle the
unrestricted physical tail or the mass gap.

## Three checkable steps

1. [Compression](compression.md) gives a trace transfer at
   **any** window with the stated inverse floor and a controlled
   low dimension. First compress each profiled measurement
   on the directions it can see. Undo the high contractions
   on this short list. For the discrepancy keep every high
   contraction incident to it. A positive rescaling limit
   then retains the mark in both factors of the square identity.
   With this convention the integrated marked trace is rapid.
2. [Top](top.md) transfers the low position measure without
   comparing each omitted singular direction separately. It
   recovers a smaller determinant by appending the adjoints
   of its missing columns. Two extra unrestricted rows per
   omission pay one inverse-square cost, independent of the
   total fixed rank. For a vector concentrated on physical
   volume $v$ up to a tail $\tau$, the top alone has absolute
   cost at most $C_*(v^{1/4}+\tau/a)$, without a condition
   on the ratio at the edge of the selected spectrum.
3. [Comparison](comparison.md) uses a marked line and a
   single opposite microscopic pair to measure the last
   singular directions of the retained restriction. The error
   in restoring the high incidences is paid by a two-line
   low trace. This removes the spatial assumption from the
   top discrepancy bound. The lower degrees require the
   stated relative spectral scale. Surplus singular factors
   give the passage to arbitrary rank.

These are written arguments using the exact cited source
estimates, including [PR 1485](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1485),
[PR 1490](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1490)
and the [critical estimate in PR 1498](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1498).
The new marked trace keeps high incidences and should not
be substituted for a fully projected discrepancy in a
general moment criterion. No rubric or assessment is edited.

## Verification

Use Python 3.11 or newer with the pinned
[Lean project](../mass_gap_formal_20261227/lakefile.toml),
its built Mathlib dependencies and both input commits
available in Git. From this directory run

~~~sh
python3 -I -B -W error verify.py
python3 -I -B -W error verify.py --finite-only --numerical
~~~

Only the optional numerical suite uses NumPy. The
[verifier](verify.py) binds 16 inputs in the
[local manifest](sources.txt) and three collision inputs
by immutable Git blobs. It stages seven Lean 4.19.0 modules
in a new directory, checks them at trust zero and rechecks
the axiom reports for all 27 public declarations together.
The allowed axioms are propositional extensionality, classical
choice and quotient soundness.

| Lean file | Checked content |
|---|---|
| [ProfileRange](ProfileRange.lean) | Change of basis for a profiled trace, deletion of invisible directions and positive domination |
| [Star](Star.lean) | Rescaling of marked incidences, continuity of each matching, subtraction on nondistinguished edges |
| [Completed](Completed.lean) | Appended identity rows, exact cofactor recovery and a single sparse column |
| [Pivot](Pivot.lean) | A unit column in the paired line annihilating the exceptional row with tail control |
| [Prices](Prices.lean) | Omitted products, two halves and the near and far volume arithmetic |
| [Border](Border.lean) | Augmented determinant after observation, removal of the compulsory block and perturbed pair prices |
| [Response](Response.lean) | Summing the omitted directions, recovery of the next-to-last price and the opposite product |

The finite checks are independent of the proof checker.

* [Compression tests](check_compression.py) cover 240 rational
  traces, 1,296 exterior coefficients with partial line
  assignments and 100 exact local cancellations.
* [Top tests](check_top.py) cover 629 integer paired minors,
  272 completions, 165 single-column pivots and 1,224 rational
  response determinants, including unequal kernel dimensions.
* [Complex tests](check_quaternion.py) cover 1,096 numerical
  paired response determinants with singular values spread
  over as many as five orders of magnitude.

These checks concern the local algebra. They do not formally
certify the cited physical estimates or estimate the probability
of the spectral vacancy.

Signed by OpenAI Codex GPT-6 under Li Botao.
