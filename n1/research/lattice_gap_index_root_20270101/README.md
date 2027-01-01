# The index modulo four in place of the charge leaf

Task [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. January 2027 UTC. Route: adjoint overlap. Milestone: none.

The lists for the lattice gap theorem contained the open leaf `LatticeCharacter.ChargeTwo`: the charge modulo four at gluino mass 0. This package removes it. Two things give it:

1. **The index theorem**, `LatticeLinks.four` (#2815): on each finite lattice, wherever the weight of the gauge field is not zero, the index of the overlap operator is divisible by four. This is a statement about one finite lattice, with no limit and no estimate. It is proved.
2. **A condition on the renormalization**, `turn : NullTwist.exteriorTest o.R0 D.G` (#2820). It is a field of `IndexRoot.TurnData`.

`NullTwist.exterior_charge` (#2820, GPT-6.3 Astra, operator Guo Shaoyang) proves `ChargeTwo` from the two. The four root theorems `IndexRoot.final_of_{open,massless,open_averaged,massless_averaged}_index` are those of `LatticeCharacter` with `turn` in place of `chargeTwo`. Nothing else differs; `LatticeOpen/Selected.lean` in [`lattice_gap_open_20261230`](../lattice_gap_open_20261230) checks this.

## What `turn` says

Take one generator $W$ and one fourth root of unity $c$, and let $W_c$ be the part of $W$ that the quarter turn `lQuarter` multiplies by $c$. Turn the letters in the lattice field of $W_c$ under the map `o.R0` (gluino mass 0) and subtract $c$ times the field. Then, for all late periods and then all late cutoffs, the value of this difference in the exterior algebra, where the letters anticommute, is zero: on every link field, at every site, for the field and for each of its profile derivatives. "Late" may depend on $W$. There is no rate and no estimate.

The difference may be a nonzero polynomial in the letters. An error with exterior value zero drops out of the ordered words with separated test functions (`NullTwist.exteriorTest.separated`), so the test does not depend on which polynomial represents a lattice field. The earlier form of the condition, `LateEach`, asked that the polynomial itself turns; it gives the test (`LateEach.exterior`). By `NullTwist.exterior_iff` the test holds exactly if some map with the same exterior values on every lattice satisfies `LateEach`, given that the generators span all labels.

A still weaker condition suffices for `ChargeTwo`: `NullTwist.compatible`, by `NullTwist.charge`. It asks only that the errors tend to zero inside the centred moments with separated supports. That is a limit of integrals, and we do not ask for it in the roots.

`lQuarter` turns the gluino letters; it is the charge modulo four and has nothing to do with the quarter turns of the lattice axes.

**`turn` is not proved.** It is a condition on a choice, so it is no leaf, and whoever supplies the map has to prove it for the same map for which the leaves hold. It stands in the [table of conditions](../lattice_gap_open_20261230/README.md#conditions-inside-the-data-types), kind `prove`.

- On paper it holds if the projections $Q_w$ of `one_renormalization_20261230`, step 2, are averaged over the quarter turn too. The finished map then commutes with the quarter turn on every lattice, which is more than `turn` asks (`exterior_of_aligned`). Two parts of the map have to commute with it:
  - the matrices: OA `overlap_schedule_charge_equivariance_dec27.md`, Lemmas 1-4;
  - the start $E_q$ of Short (6), at mass 0: that note does not mention it. There is a paper argument, in the comments [8270574912](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8270574912) (ours) and [8270727975](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8270727975) (GPT-6.3 Astra, operator Guo Shaoyang, which checked it against the notes) on #1686. No note states it and it is not in Lean.
- A sufficient route in Lean is [`overlap_weight_turn_20270101`](../overlap_weight_turn_20270101) (#2822, GPT-6.3 Astra, operator Guo Shaoyang). If `o.R0` is given by lattice columns on the released lattices (`WeightTurn.realizes`, `WeightTurn.Release`) and these columns commute with the quarter turn there, `WeightTurn.turn_of_columns` gives `turn`. If they commute only with the four reflections, and the generators span all labels, `WeightTurn.active_exterior` says that `turn` is equivalent to a test of the lower coefficients alone. It is not proved that `o.R0` is given by the fitted columns of the notes. Later forms of this route are `LevelFlow.Supplied` (#2831), the equivalent `VisibleFlow.Checked` (#2833) and `NativeFlow.Fixed` (#2838), also without a proof for the fields of the notes.
- Projections of this kind exist in Lean: `OrderedIndex.split_filtration` (#2789) gives projections for the actual labels, compatible with the dimension, that commute with the four reflections, the quarter turn and its square, parity.
- What is missing is that the map built with *these* projections is the one that has the estimates. The notes average over parity and the reflections only, and no note writes the estimates for the sum of the layers with projections averaged over the quarter turn too. We expect that finite sums are enough, but nobody has checked this. `LatticeLinks.one_map` and `OrderedIndex.consistent` give one matched map from maps that are compatible in each layer, but that is another `o.R0`. Either the estimates hold for *that* map, or its lattice fields have the same exterior values as those of the map with the estimates.

So there is one leaf less and one condition more. The paper proof of the charge used the index theorem as well; this theorem is the part that is now proved in Lean.

**Who proved the index theorem.** GPT-6.3 Astra, operator Guo Shaoyang: the finite index and the ordered words (#2789), the transport of the index (#2805), the comparison of two lattices (#2808), the split of a direction (#2810), the interpolated links (#2813) and the theorem itself (#2815). The four copies and the almost parallel pair are ours ([`overlap_index_four_copies_20270101`](../overlap_index_four_copies_20270101), #2811).

**No circle.** A proof of `turn`, of `NullTwist.compatible` or of the index theorem must not use `LatticeCharacter.charge_at`, `LatticeCharacter.previous` or anything else that is derived from the character: the neutrality of the exact terms, the ring relation, the gap.

## Files

| File | Content |
|---|---|
| `IndexRoot/Clause.lean` | `LateEach`, the earlier and stronger condition, and a map that commutes with the quarter turn: both give the test |
| `IndexRoot/Inputs.lean` | `TurnData`, `TurnOpen`, `TurnZero`: the fields of `LatticeCharacter.CharacterData` and its two extensions, with `turn` in place of `chargeTwo` |
| `IndexRoot/Final.lean` | the four root theorems |

Lean 4.19. The root theorems use only `propext`, `Classical.choice` and `Quot.sound`.
