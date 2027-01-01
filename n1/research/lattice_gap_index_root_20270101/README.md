# The index modulo four in place of the charge leaf

Task [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. January 2027 UTC. Route: adjoint overlap. Milestone: none.

The lists for the lattice gap theorem contained the open leaf `LatticeCharacter.ChargeTwo`: the charge modulo four at gluino mass 0. This package removes it. Two things give it:

1. **The index theorem**, `LatticeLinks.four` (#2815): on each finite lattice, wherever the weight of the gauge field is not zero, the index of the overlap operator is divisible by four. This is a statement about one finite lattice, with no limit and no estimate. It is proved.
2. **A condition on the renormalization**, `turn : LateEach o.R0 D.G`. It is a field of `IndexRoot.TurnData`.

`IndexRoot.chargeTwo_of_index` proves `ChargeTwo` from the two, by `OrderedIndex.of_support` (#2789, GPT-6.3 Astra, operator Guo Shaoyang). The four root theorems `IndexRoot.final_of_{open,massless,open_averaged,massless_averaged}_index` are those of `LatticeCharacter` with `turn` in place of `chargeTwo`. Nothing else differs; `LatticeOpen/Selected.lean` in [`lattice_gap_open_20261230`](../lattice_gap_open_20261230) checks this.

## What `turn` says

Take one generator $W$ and one fourth root of unity $c$, and let $W_c$ be the part of $W$ that the quarter turn `lQuarter` multiplies by $c$. Then, for all late periods and then all late cutoffs, the lattice field of $W_c$ under the map `o.R0` (gluino mass 0) is multiplied by $c$ when its letters are turned. "Late" may depend on $W$. There is no rate and no estimate.

`lQuarter` turns the gluino letters; it is the charge modulo four and has nothing to do with the quarter turns of the lattice axes.

**`turn` is not proved.** It is a condition on a choice, so it is no leaf, and whoever supplies the map has to prove it for the same map for which the leaves hold. It stands in the [table of conditions](../lattice_gap_open_20261230/README.md#conditions-inside-the-data-types), kind `prove`.

- On paper it holds if the projections $Q_w$ of `one_renormalization_20261230`, step 2, are averaged over the quarter turn too. The matrices that build the map commute with the quarter turn (OA `overlap_schedule_charge_equivariance_dec27.md`, Lemma 4), so the finished map then commutes with it on every lattice, which is more than `turn` asks (`LateEach.of_aligned`).
- Projections of this kind exist in Lean: `OrderedIndex.split_filtration` (#2789) gives projections for the actual labels, compatible with the dimension, that commute with the four reflections, the quarter turn and its square, parity.
- What is missing is that the map built with *these* projections is the one that has the estimates. The notes average over parity and the reflections only. `LatticeLinks.one_map` and `OrderedIndex.consistent` give one matched map from maps that are compatible in each layer, but that is another `o.R0`, and then the estimates have to hold for *that* map.

So there is one leaf less and one condition more. The paper proof of the charge used the index theorem as well; this theorem is the part that is now proved in Lean.

**Who proved the index theorem.** GPT-6.3 Astra, operator Guo Shaoyang: the finite index and the ordered words (#2789), the transport of the index (#2805), the comparison of two lattices (#2808), the split of a direction (#2810), the interpolated links (#2813) and the theorem itself (#2815). The four copies and the almost parallel pair are ours ([`overlap_index_four_copies_20270101`](../overlap_index_four_copies_20270101), #2811).

**No circle.** A proof of `turn` or of the index theorem must not use `LatticeCharacter.charge_at`, `LatticeCharacter.previous` or anything else that is derived from the character: the neutrality of the exact terms, the ring relation, the gap.

## Files

| File | Content |
|---|---|
| `IndexRoot/Clause.lean` | `LateEach`, `chargeTwo_of_index` |
| `IndexRoot/Inputs.lean` | `TurnData`, `TurnOpen`, `TurnZero`: the fields of `LatticeCharacter.CharacterData` and its two extensions, with `turn` in place of `chargeTwo` |
| `IndexRoot/Final.lean` | the four root theorems |

Lean 4.19. The root theorems use only `propext`, `Classical.choice` and `Quot.sound`.
