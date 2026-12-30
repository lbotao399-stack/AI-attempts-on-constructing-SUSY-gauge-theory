# A local Ward identity from charge matrix elements

[WeakWard.ward](WkWard.lean) derives the single-field part of
[Operators, Theorem 4(b)](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L124-L150)
on the **whole smooth domain**. The argument works for both chiralities
and keeps the given charge normalization and order of multiplication.

## Hypotheses and coverage

Use the [same 46 physical fields and ordinary norm totality](../overlap_translation_core_20261230/README.md).
Replace the single-field localized Ward input by [Inputs](WkClaim.lean).
For each spin component of each chirality supply one sequence of compact
Schwartz tests with normalized complex smooth compact clocks. Require
`f_n(t,x) = η_n(t)` on `|x| < R_n + |t|`, with `R_n` tending to infinity.
The matrix elements must converge to those of the given global charge
on pairs from the [original local span](../gap_of_theory_20261227/GoT/Defs.lean#L347-L351).
Different channels may use different sequences.

The conclusion [LocalWard](WkTarget.lean) holds for **every** normalized
clock and causal plateau enclosing the given compact diamond insertion.
The plateau test in this conclusion can be Schwartz without compact support.

| Original statement | Lean result and boundary |
| --- | --- |
| Theorem 4(a), global variation | Retained as `Seed.variation`. |
| Theorem 4(b), one insertion | [ward](WkWard.lean), then [specialize](WkSpecial.lean) for real clocks with the original margin. |
| Theorem 4(b), ordered products | [stable](WkStable.lean) and [ordered](WkOrdered.lean) pass the charge error through each fixed list with parity on each label. |
| Theorem 4(c), graph decay | [vacuum](WkVacuum.lean) reduces all orders on local vectors to the same assertion on the vacuum for any scalar weights. The vacuum estimate remains a physical input. |

A product sequence with spatial radius minus clock width tending to infinity
[has the required geometry](WkProduct.lean). If the norm estimate of
Theorem 4(c) is supplied, already order zero implies the
[matrix limit](WkStrong.lean). The converse is not used.

## Proof

1. For two clocks the difference has integral zero. Its
   [compact primitive](WkPrim.lean) gives a spacetime primitive after
   multiplication by a smooth cutoff equal to one on the needed compact
   region. On the causal plateau its time derivative is the clock difference
   and its spatial derivatives vanish. Current conservation, with the
   [time derivative convention](WkTime.lean), and graded locality therefore
   give [exact independence](WkDrop.lean) of the local action.
2. Test this constant action on two local vectors. Act on the ket in the
   first term and use the reflected field on the bra in the second. Both
   new vectors remain local, so the [two limits](WkMatrix.lean) give the
   global variation. [Adjoints and density](WkDual.lean) extend the equality
   to all smooth inputs without moving an unbounded field through a limit.
3. Each growing admissible family now has eventually vanishing graded
   action for its difference from the global charge. The ordered identity
   follows by finite induction. The field bound carries graph convergence
   of the weighted vacuum error through each fixed compact insertion.
   Conversely the empty word is local.

[restore](WkSupply.lean) supplies the original `SYM` record, hence
[gap and sharp](WkEnd.lean) follow conditionally. This does not identify
a lattice limit with those data, give a rate for the vacuum, turn weak
convergence into strong convergence, exchange two moving charges, or
prescribe Euclidean contact terms.

## Reproduction


Use Lean 4.19.0 with the library roots of the original mass gap verification.
In this directory run

```sh
python3 -I -B -W error ward.py --sources-only
python3 -I -B -W error ward.py --jobs 8
```

`--lean` selects the executable and repeated `--library` options select
library roots. The second command builds the project closure. For previously
built matching objects use `--replay-only DIR`. Both kernel modes rebuild
33 statement modules separately, compare their bytes and check the inherited
targets and seven new theorem types. The original progress message about two
statements refers to the initial pair only.

The recorded run reused checked objects. A fresh Lean kernel checked
2,378 project modules, 10,322 modules including libraries, 73,087 constants
and 572 extension declarations. The [57 new names](declarations.tsv)
in 30 modules comprise 41 theorems and 16 definitions.
Only `propext`, `Classical.choice` and `Quot.sound` occurred.
The kernel client SHA-256 was
`b326d03747fd63a446184d07ecece3114dcf79a130532c621604bbe0fd4a45b7`.

A separate traversal of types and proof bodies found 925 project
declarations in 135 modules under `ward`, 37 in three modules under
`ordered`, and 73 in five modules under `vacuum`. None uses `GoT.SYM`
or `LocalStress.OneWard`. The only physical projection under `vacuum`
is `field_bound`.
