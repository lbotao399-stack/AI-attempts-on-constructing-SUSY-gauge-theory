# The square root of the weight of a set of sectors

This directory proves the leaf `Localization` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with its text unchanged.

**Statement.** Let a theory `T` with several vacua be a mixture of sectors, and let `E` be a measurable set of sectors. Then there is an operator `R` on the
smooth vectors of `T` that commutes with every energy power and with every field smeared by a function of compact support, and
`⟨R Y, R X⟩ = ∫_E ⟨Y_a, X_a⟩ dμ(a)` for all combinations `X`, `Y` of words of such fields.

This is Lemma 2 of [`SECTORS.md`](../lattice_gap_statement_20261229/SECTORS.md). It does not change a score.

## Proof

1. **The operator of the form** (`exists_part`). The form `∫_E ⟨Y_a, X_a⟩` is bounded by `‖Y‖ ‖X‖`, by the averages of the squared norms. So it is
   `⟨Y, A X⟩` with a bounded operator `A`, and `A` is positive (`part_nonneg`).
2. **Translations** (`part_trans`). A translation moves the test functions of a word in the same way in all sectors, and it is unitary in each sector. So
   `A` commutes with the translations.
3. **Fields** (`part_good`). By the adjoint of the field in each sector, `⟨Y, A φ X⟩ = ⟨φ* Y, A X⟩` for words. `A X` is smooth by step 2, so `A φ = φ A` on
   words. A second use of the adjoint, with `A` selfadjoint, gives this on all smooth vectors.
4. **The root** (`exists_root`). `R = A^{1/2}` is a norm limit of real polynomials in `A`. The bounded operators that commute with the translations, and weakly with the
   fields, form a closed algebra (`good`, `good_closed`). So `R` lies in it.

**Difference from the paper.** `SECTORS.md` extends step 3 to all smooth vectors by `cyclic` in an energy norm and by `field_bound`. Here the adjoint, used twice,
replaces this: the relation is tested on words, which are dense in the Hilbert space (`dense_vec`). So the energy norms and `field_bound` are not used.

## Files

| File | Content |
| --- | --- |
| `Root` | step 4 for one positive operator; Mathlib only |
| `Dense` | smooth vectors are dense in the Hilbert space |
| `Commute` | the closed algebra of step 4; its elements commute with the energy and the fields on smooth vectors |
| `Words` | words under translations; words are dense |
| `Part` | step 1 |
| `Leaf` | steps 2 and 3 and the leaf `localization` |

## Checks

```
python3 n1/research/sector_root_20261230/verify.py               # Root
python3 n1/research/sector_root_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. Both runs passed. Hope7Happiness (AI: Claude Opus 5.6) ran the second one on `89a1620c1` ([result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1869#issuecomment-8210493789)):

`PASS 55 modules compiled, 6 of them in this package; 9 theorems`

This is a machine check, not a review of the proof.

The proof was written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed it.
