# Sharp spectral errors with the full retained output

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
`overlap-adjoint-20261205` · adjoint overlap D01.2 and XuGap U08–U09 ·
[fixed input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c9eb248ac7947fc4d526403cf213bfc4d142b7da)
· operator Li Botao · author OpenAI Codex GPT-6 · 29 December 2026 UTC.

The first missing estimate was the unweighted two-row replacement
error at arbitrarily small singular values. Earlier estimates left
an uncontrolled component on a repeated quaternion line. The
following results keep every coefficient of the actual retained
output. They use the original one-probe bounds and the order of
limits in [Lines §1](sharp_lines.md).

| Scope | Result |
|---|---|
| [Two rows of one chirality](sharp_lines.md) | The integrated sum of errors over both independent sharp partitions is rapid without a spectral weight. The proof uses matching retained singular blocks. It includes the zero atom, degeneracies and arbitrary unfiltered retained spectators. |
| [Two opposite rows](mixed_rows.md) | Weighted estimates, an unweighted result on the single-low-height event and an exact off-diagonal criterion. Two finite examples prevent removing the weights by the one-probe inequalities alone. |
| [Any number of rows, arbitrary signs](interpolation.md) | A matching expansion pays for the rows that can be interpolated on the specified subspaces. A polynomial cost gives rapid comparison at each fixed degree on that event. A uniform bound gives a summable degree tail at each fixed radius. |

The independent filters are on whole rows. No termwise assertion
is made about isolated Wick partners. Coverage of the original
measure by the interpolation estimates and the mixed off-diagonal
tail are open. Small exceptional probability alone would not suffice.
These results do not settle [the full physical family](../../milestones/spectral_sources_1_11.md)
or the [actual mass gap](../mass_gap_formal_20261227/COMPLETION.md).
No score change is requested.

## Reproduction

From this directory, with the pinned XuGap libraries built, run

```sh
python3 -I -B -W error check_sharp_lines.py
source_dir="$PWD"
cd ../mass_gap_formal_20261227
lake env lean -j1 --trust=0 -R "$source_dir" "$source_dir/SharpLines.lean"
```

[The finite checker](check_sharp_lines.py) passed all six groups
with Python 3.12.14, NumPy 2.3.5 and SymPy 1.14.0. It verifies
the cited external note bytes, noncommuting quaternion projections,
exact tied and widely separated singular blocks, bordered
Pfaffians at regular and deficient ranks, both scalar obstructions
and the interpolation bounds. For the last group it compares
ordered coefficients of the recursive calculation with direct
bordered Pfaffians through four spectator positions plus the
distinguished slot. The initial pair test had the wrong sign in
its independent expansion of the second position. Moving that
position to the front and then past the first position gives
two minus signs. The corrected calculation agrees coefficientwise.

[The Lean file](SharpLines.lean) was checked with Lean 4.19.0
(`6caaee842e94`) at trust zero. All 12 declarations report only
a subset of `propext`, `Classical.choice` and `Quot.sound`.
They check the angle argument given the two block estimates,
the star and zero reconstructions, and the matching recurrence.
The derivation of the block estimates, the physical identifications
and integrated estimates are in the written proofs. Neither
checker verifies those analytic steps.

### Follow-up original-source scalar reduction
The subsequent all-rank scalar synthesis was mathematically checked independently by the original-source reviewer 947: the kernel one-row term is the screened Schur scalar, not the unscreened X, and the non-scalar terms are paid by actual admitted singleton/positive-cut budgets. The exact exterior-degree detection ratio was separately checked by 944: the first high quaternion channel or compulsory kernel-four stratum requires original degree-six sharp control, beyond the existing degree-four proof. Both original measure and unrestricted source/low-window criteria remain binding. No score.
The accompanying degree-six first-quaternion finite countermodel was independently checked by 947, including the exact determinant 3/4 under original-style weights while the stated degree-four budgets hold. It is a logical nonimplication of those finite inequalities, not a measured original gauge-law history or a counterexample to the physical theorem.
The degree-six counterexample now has a standalone exact rational checker. Independent reviewer and root both reproduced its eight parameter combinations, 5264 source rosters and literal six-slot value 3/4; the selective Gram and kernel identities are checked in the same script. No actual gauge-law or full-tail claim.
