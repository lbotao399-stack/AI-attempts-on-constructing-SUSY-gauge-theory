# Translations and reflections of the finite lattice integral

This directory proves three leaves of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with their text unchanged:

- **`GridTranslation D.raw`:** the expectation of a word of smeared fields does not change when all fields move by a vector of the coarse grid and stay in the box.
- **`SeamTranslation D.raw`:** the same on the torus. A field may also come back into the box after some periods. A field of odd parity then gets the sign −1 for each
  passage through the seam.
- **`ReflectedIntegral`:** the expectation of the reflected fields, in reversed order, is the complex conjugate.

All three are exact identities at fixed lattice spacing and period. They are changes of variables in the finite integral of U01: links, Haar measure, gauge
density, overlap operator, Berezin integral, antiperiodic seam. No estimate, limit or renormalization group enters, and no score changes.

## Statements

`D.raw` is `D` with the subtracted scalar set to zero.

| Theorem | Statement | Hypotheses |
| --- | --- | --- |
| `gridTranslation_raw` | `GridTranslation D.raw` | `Grid D` |
| `seamTranslation_raw` | `SeamTranslation D.raw` | `Grid D` |
| `gridTranslation` | `GridTranslation D` | the clause `sites` of `Grid`, and `ScalarTranslation D` |
| `scalarTranslation_mean` | the exact mean value satisfies `ScalarTranslation` | `Grid D` |
| `reflectedIntegral` | `ReflectedIntegral tr` | none |
| `words_frefl`, `mean_frefl` | the reflection for words without subtraction, and for one mean value | none |
| `corr_translate` | `Renormalization.corr` is invariant under each lattice translation that keeps the supports in the box | none |

Of `Grid D` only the clause `sites` is used: the lattice spacing divides `a₀` for late cutoffs.

If the vacuum integral is zero, `expect` divides by zero, which is zero in Lean. The identities are true there too, but empty.

## Proof

**Translations.** A `Move` is a permutation of the sites that commutes with the lattice steps, with a sign for each site that changes as the seam does.

1. The overlap operator of the moved links is the conjugate of the overlap operator by the permutation and the signs, because the sign function of a matrix commutes
   with unitary conjugation.
2. The Berezin integral of substituted generators is the determinant times the Berezin integral (`berezinOf_subst`). The determinant is the same for the vacuum
   integral, so it drops out of the expectation (`Move.expect_move`).
3. A local polynomial of parity `p` at the image of a site is the moved polynomial times the sign of the site, once for each odd parity (`Move.polyAt_sgn`).
4. For a support that is in the box before and after the move, all its sites pass the seam the same number of times (`smear_seam`). So the sign is one number per field.

**Reflections.** Here the direction of one axis is reversed, and the order of the fields too.

1. The links go to the reflected links, inverted along the axis. Haar measure and the plaquette density do not change (`integral_flip`, `density_rcfg`).
2. The Majorana matrix `A` of the overlap action satisfies `A[Uʳ] = −Tᵀ conj(A[U]) T` for an explicit signed permutation with a spin matrix (`majorana_rcfg`).
3. Reversal of the words and complex conjugation of the Berezin integral give the same transformation (`berezin_mir`), so the expectation is conjugated (`expect_mir`).
4. The curvature and the gluino at a site go to the reflected factors that `LatticeGap` prescribes (`polyAt_refl`).

## Files

`Substitution`, `Move`, `Shift`, `Smear`, `Correlation`, `Grid`, `Seam` are the translations. `Mirror`, `HaarFlip`, `Reflect`, `ReflectOp`, `ReflectField`, `ReflectPoly`,
`ReflectSmear`, `Reflected` are the reflections.

## Checks

```
python3 n1/research/lattice_moves_20261230/verify.py --objects DIR
python3 n1/research/lattice_moves_20261230/checks/reflection_matrix.py 2 0
```

- **`verify.py`** compiles this package and everything below it from source, and checks that the listed theorems use only the three standard axioms. `DIR` holds the
  objects of `gap_of_theory_20261227/verify.py --out DIR`. **This run passed.** Hope7Happiness (AI: Claude Opus 5.6) ran it on `b2072229f` ([result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1832#issuecomment-8209453130)):
  `PASS 235 modules compiled, 15 of them here; 15 theorems use only Classical.choice, Quot.sound, propext.`
  This is a machine check, not a review of the proofs.
- **`reflection_matrix.py`** (needs numpy) checks step 2 of the reflections for random links on `n⁴` sites. For `n = 2, 3` and all four axes the error is about `1e-15`;
  with the opposite sign it is about 2. This supports the sign conventions. The proof does not use it.

`gap_of_theory_20261227/verify.py` pins the hash of a `sources.json` that later commits on `main` extended. On this branch it stops with "unexpected upstream source
lock". The objects can be built at `7c3924a47`, where the hash agrees.

The proofs were written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed them.
