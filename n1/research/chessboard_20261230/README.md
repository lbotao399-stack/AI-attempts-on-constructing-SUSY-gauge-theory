# From many fields to one operator: the leaf `Chessboard`

This directory proves the leaf `Chessboard` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with its text unchanged: `Board.chessboard : ∀ P E, Chessboard P E` has no
hypotheses.

**Statement.** Suppose that a product of any number of separated fields on the torus is bounded by one factor for each field and one factor for the volume (`ManyFields`). Suppose also the lattice leaves
of the first bounds (`Leaves`), cyclic translations (`SeamTranslation`), and that the limit has functions at points, is invariant under translations and is reflection positive. Then in each limit theory one
field near time zero is an operator between states at the distance `ε`, with a norm of at most `C / ε^N` times a Schwartz seminorm of the test function (`OperatorBound`).

**This does not change a score.** `Chessboard` is an implication. All its premises are leaves of the DAG package and stay open: `ManyFields` is the estimate of the renormalization group, and `ReflectionPositive`,
`MassComparison`, `SeamTranslation`, `PointFunctions`, `Translations` and `ReflectionPositivity` are the others. What is proved here is that no further estimate on the lattice is needed for `OperatorBound`.

## Relation to the note

The proof follows *Operators* (`overlap_schedule_operators_dec26.md`), Lemma 1 (17), Proposition 2 (18), and the passage to `ε` in Theorem 1. No gap was found in it. There are four differences.

* The cells have the side `ℓ = 2 m a₀` for one `m` of `Grid`, not `1/2`. So `ε` and `ℓ` need not be commensurable: the slabs have the width `2e` with `e = ℓ / 2M` and `4e ≤ ε`.
* The number `2 H` of cells on an axis need not be a power of two. The chessboard estimate is proved with the supremum over all tilings, which is doubled along one axis after the other.
* The note takes the limit of long chains for words with small supports. Here the iteration works for each finite sum of words, with constants that may depend on the words.
* The state with the best constant is not needed: contraction under translations is the same iteration with the constant 1.

Of `Leaves`, the fields `translation` and `filled` are not used: `SeamTranslation` and `ManyFields` replace them.

## Proof

1. **One period, one kind of content per cell** (`Tiling`). A function on tilings of the torus with reflection positivity in all cell walls, and at most 1 on tilings with one kind only, is at most 1 on all tilings.
2. **Words** (`Limit`, `Pieces`, `Cells`, `Words`). A word whose fields lie in cells is a tiling. Each kind of cell has its own set of labels, distance `ε` and factor `A` per field. By 1 and `ManyFields`
   the word is at most the product of the factors `A` of its fields. The factor of a field depends only on the kind of its own cell. This is (17).
3. **The limit theory** (`Centre`, `Period`). The mean values are subtracted in place of the scalar `z` (a factor 2 for each field), `MassComparison` changes the mass, and the period tends to infinity along the selection.
4. **States** (`Value`, `Form`). Words are linear in each field, null labels give zero, and common translations change nothing. The form of reflection positivity on finite sums of words satisfies the Cauchy–Schwarz
   inequality. If `⟨φₙ x, φₙ y⟩ = ⟨x, φ₂ₙ y⟩` and the matrix elements of `φₙ` grow at most like `Rⁿ`, then `⟨x, φ₁ x⟩ ≤ R ⟨x, x⟩` (`iterate`).
5. **Small pieces** (`Split`). A test function is a finite sum of functions with supports of size `a`. The sum of their seminorms is at most `C a^(-r-8)` times one Schwartz seminorm, for each size of the support.
6. **Planes** (`Planes`, `Mixed`, `Slabs`, `Chain`). Take `k` copies of one field and its reflection at the times `e, 3e, 5e, …` between two words of `q` fields with small supports. For each `k` some planes
   avoid all supports. A slab lies in one cell in time, and one cell contains at most `M` slabs. So all but `q M` of the copies lie in cells without other fields, and the value is at most `D Xᵏ`, where `X = 2 A N` depends on
   the one field only.
7. **All words** (`Refine`). Words with other labels and larger supports are finite sums of those in 6. This changes `D`, not `X`.
8. **The norm** (`Operator`, `Leaf`, `Final`). By 4 and 7 the operator of one small piece has the norm at most `X`. A piece at the time `t` with `|t| ≤ ε/2 + e/4` leaves room for translations by `ε ± t - e ≥ 0` on both sides,
   which are contractions. The sum over the pieces gives the power `N = K + r + 8`, where `K` and `r` are the numbers of `ManyFields` for the reflections of the one label.

## Checks

```
python3 n1/research/chessboard_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. The script compiles this package and the DAG package below it with `--trust=0`, and checks that the theorem has exactly the type
`∀ P E, LatticeDag.FieldNodes.Chessboard P E`.

Result with Lean 4.19.0 against the DAG package at `c5a4c6e9d`:

```
PASS 115 modules compiled, 18 of them here; 11 theorems use only Classical.choice, Quot.sound, propext.
```

This is a machine check, not a review of the proof. It does not say that the premises of the leaf hold.

The proof was written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed it.
