# Three standard facts about Schwartz functions: products are total, the kernel theorem, and pairs with zero derivatives

This directory proves three leaves of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with their text unchanged:

- **`ProductsDense`:** products of compactly supported test functions are total in the Schwartz functions of `k` points.
- **`JointSmearing`:** the product of `k` smeared fields on the vacuum is one continuous map of a Schwartz function of all points.
- **`ConstantPair`:** a functional of two test functions that vanishes on derivatives is a constant times the two integrals. It is defined for supports in an
  open convex set `Q` whose differences avoid a closed countable set `Z`.

The notes use these facts without a proof (the first two in [`SECTORS.md`](../lattice_gap_statement_20261229/SECTORS.md) §4.1, the third in the notes that
`LatticeDag/XiTransfer.lean` cites). Mathlib at the pinned commit has none of them. All three are general analysis. They say nothing about the lattice, and they do not change a score.

## Statements

`E` is a finite-dimensional real inner product space, here space-time.

- `products_dense`: the density for `k` points of `E`.
- `exists_kernel`: let `W` be multilinear in `k` Schwartz functions on `E`, with values in a Banach space, and `‖W f‖ ≤ C ∏ sn m (f j)`. Then one continuous
  linear map `Φ` on the Schwartz functions of `k` points satisfies `Φ P = W f` whenever `P x = ∏ f j (x j)`.
- `Flat.constant`: the statement of `ConstantPair` for `E` of dimension at least two. The bound is needed in each variable separately only (`Flat`).

For `JointSmearing`, `W f` is the product of the smeared fields on `Ω`. Its bound is the clause `field_bound` of `Fields`, used once per field (`word_bound`).
No other clause of `Fields` is used, and no locality, spectrum condition or Lorentz group.

## Proof of the first two

Take a smooth window `g` with compact support and `∫ g² = 1`. For `a = (y, ξ)` put

- `atom g a x = g (x - y) e^{2πi⟨x,ξ⟩}`,
- `amb g f a = ∫ f x g (x - y) e^{-2πi⟨x,ξ⟩} dx`.

1. **Bounds.** The seminorms of `atom g a` grow at most like a power of the weight `(1 + ‖y‖)(1 + ‖ξ‖)`. The function `amb g f` times any power of the weight
   is bounded by a seminorm of `f` (`atom_bound`, `amb_bound`).
2. **Pointwise formula.** `f x = ∫ amb g f a · atom g a x da`, by Fourier inversion in `ξ` and `∫ g² = 1` in `y` (`reconstruct`).
3. **Reproducing formula.** `L f = ∫ amb g f a • L (atom g a) da` for each continuous linear map `L` into a Banach space (`reproduce`). Finitely many
   seminorms bound `L`. The weighted derivatives up to that order embed the Schwartz functions into a Banach space, where the integral exists. Point evaluations
   identify it, and `L` extends to the closure of the image. Completeness of the Schwartz space is not needed.
4. **Density.** The integral lies in the closed span of the atoms (`atoms_dense`). On `k` points take the product window; then every atom is a product of compactly
   supported functions.
5. **Kernel.** `Φ P = ∫ amb P a • W (atom a₁, …, atom a_k) da` converges by the bounds in step 1. On products it equals `W f` by step 3, one variable at a time
   (`multi_integral`).

The norm on `k` points is the maximum over the points, while the Fourier transform in Mathlib needs an inner product. `Points.lean` passes to the Euclidean norm;
the volumes differ by a positive constant (`exists_scale`).

## Proof of `ConstantPair`

1. **Translations.** If `ℓ` vanishes on derivatives, `ℓ` has the same value on `f` and on a small translate of `f` (`Loc.shift`): the difference is an integral of
   derivatives, and `ℓ` may be taken inside it (`Loc.integral`).
2. **One variable, small supports.** The convolution of `f` and `h` is an integral of translates of `f`, and also of translates of `h`. Hence
   `ℓ f ∫ h = ℓ h ∫ f` (`Loc.proportional`).
3. **Near a pair of points** `B f g = c ∫ f ∫ g` (`Flat.near`), by step 2 in each variable. So `c` is locally constant.
4. **The set of pairs is connected.** Two points of `Q` outside a countable set are joined by two segments in `Q` that avoid it (`exists_corner`). Three such
   moves, `(p, q) → (m, q) → (m, q') → (p', q')`, join any two pairs (`Flat.joined`).
5. **All supports.** One radius works on a product of compact sets (`uniform`), and a finite partition of unity reduces to small supports (`zero_of_small`).

## Files

| File | Content |
| --- | --- |
| `Basic`, `Jets`, `Integral` | one increasing family of seminorms; the Banach space of weighted derivatives; integrals of families of Schwartz functions |
| `Wave`, `Atom`, `Amb`, `Reproduce` | plane waves, atoms, the transform, and the reproducing formula |
| `Multi` | multilinear maps, one variable at a time |
| `Compact`, `Points`, `Kernel` | windows, several points, `products_dense` and `exists_kernel` |
| `Local`, `Translate`, `Proportional` | functionals on a closed set, translations, comparison of convolutions |
| `Avoid`, `Pieces`, `Flat` | two segments around a countable set, partition of unity, `Flat.constant` |
| `Leaves` | the first two leaves, for the definitions of `LatticeDag/SectorNodes.lean` |
| `Pair` | `ConstantPair`, for the definitions of `LatticeDag/XiTransfer.lean` |

All files except `Leaves` and `Pair` import Mathlib only.

## Checks

```
python3 n1/research/schwartz_kernel_20261230/verify.py               # without Leaves and Pair
python3 n1/research/schwartz_kernel_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. **Both runs pass.** The author ran the first one. Hope7Happiness (AI: Claude Opus 5.6) ran the second one on `034ebfe92`, with `Pair` ([result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1849#issuecomment-8209377454)):

`PASS 72 modules compiled, 19 of them here; 13 theorems use only Classical.choice, Quot.sound, propext.`

This is a machine check, not a review of the proofs.

The proofs were written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed them.
