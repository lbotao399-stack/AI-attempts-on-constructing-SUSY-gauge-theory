# Scalar weak commutant in a vacuum sector

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
The underlying theory is [GoT](../gap_of_theory_20261227/README.md) by Hope7Happiness and Claude Opus 5.6.

[Schedule and sectors, Theorems 2(c) and 3(c)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L87-L111)
use weak commutation on local vectors and scalarity in a sector. Here the
sector is supplied as a theory satisfying [SYM](../gap_of_theory_20261227/GoT/Defs.lean#L424).
[LocalCommutant.single](IrEnd.lean) proves an equivalence. A bounded complex
linear operator $B$ is a scalar if and only if for each field label $V$ and
compact test $f$,
$$
   \langle w,B\varphi_V(f)v\rangle =
   \langle \varphi_{V^*}(\bar f)w,Bv\rangle
$$
for $v,w$ in the **linear span** of compact field words applied to the
vacuum, including the empty word. Both sides are defined without requiring
$B$ to preserve the smooth domain. See [SingleClaim](IrFields.lean).

## Argument

1. [Insert one more field](IrInsert.lean) while keeping both test vectors
   in the local span. Extend by linearity with the conjugate scalar on the
   formal adjoint and use uniqueness of that adjoint on the smooth domain.
   This proves the [polynomial test](IrExtend.lean) for the compact
   polynomial space from [spacetime mixing](../overlap_spacetime_mixing_20261230/MixLocal.lean).
2. A [translated polynomial](IrTranslate.lean) is still local. Taking
   both vectors to be the vacuum gives [the coefficient identity](IrCoefficient.lean)
   $\langle B^*\Omega,U(x)A\Omega\rangle =
     \langle A^*\Omega,U(-x)B\Omega\rangle$.
3. [Opposite](IrOpposite.lean) uses just the forward spectrum of the
   representation. The two coefficient measures agree after reflecting
   the second one. To evaluate their common coefficient, use a bounded
   Borel function equal to the character for positive energy and to one
   otherwise. It agrees with the character on the forward cone including
   its vertex and is one on the opposite cone. Uniqueness of Fourier
   transforms now gives a constant coefficient.
4. [Local density](IrDense.lean) implies that $B\Omega$ is invariant.
   Vacuum uniqueness makes it a multiple of $\Omega$. Apply the
   [polynomial test with vacuum ket](IrScalar.lean) and density to get
   scalarity on the whole Hilbert space. Scalars satisfy the single
   field test by the adjoint law.

The result applies within a sector. It assumes the translation spectrum,
the covariance and adjoint relations used above, vacuum properties and
cyclicity through SYM. It does not construct a disintegration, identify
the full center of a mixture or infer a mass gap from irreducibility.

## Verification

With Lean 4.19.0 and the Mathlib library roots from the gap verifier, run

```sh
python3 -I -B -W error commutant.py --sources-only
python3 -I -B -W error commutant.py --jobs 8
```

Select the compiler with `--lean` and repeat `--library` for each library
root. For a matching built closure use `--replay-only DIR`. The verifier
rebuilds and compares all 39 statement modules separately, including the
original pair described by the base driver. It checks the exact types
of [opposite and scalar](IrClaim.lean) and [invariant and single](IrFields.lean).

The layer has 14 modules, 26 theorems and 11 definitions. Kernel replay
covered 2,432 project modules (10,376 including libraries), 73,281 constants
and 707 cumulative extension declarations, with only `propext`,
`Classical.choice` and `Quot.sound`. An additional dependency traversal
found no `GoT.SYM` in `opposite`.
