# Local compression and the abelian weak commutant

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
The ambient field language is [GoT](../gap_of_theory_20261227/README.md) by Hope7Happiness and Claude Opus 5.6.

## Scope

This proves the compression identities, cyclicity and the abelianness conclusion of
[Schedule and sectors, Theorem 2(a,c)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L74-L90).
Let $E$ project onto all translation invariant vectors. There may be more than one.

* [MixedVacuum.mixing](AmLimits.lean) proves $U(x)\to E$ weakly for
  $\|x\|\to\infty$ in spacetime, even along null directions. This generalizes
  [Lemma 1 in the proof of 2(d)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L287-L303).
  It uses the Poincaré representation in the theory, with neither of the predicates below.
* [MixedVacuum.compressed](AmCompressed.lean) proves that the compressions
  $EAE$ of all compact field polynomials commute on the invariant subspace,
  that odd compressions vanish there, and that $EA\Omega$ form a dense set
  there. The projection is specified by its matrix elements against invariant
  vectors in [AmCompSpec](AmCompSpec.lean).
* [MixedVacuum.abelian](AmFinal.lean) proves $BC=CB$ for any two bounded
  operators satisfying the single-field weak tests on the local span. The
  [preceding equivalence](../overlap_mixed_weak_forms_20261230/AmEnd.lean)
  also gives this conclusion for polynomial weak commutation or commutation
  preserving the common smooth domain.

The last two statements require [Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean)
and [Graded](AmLocality.lean). These give forward spectrum, a translation
invariant vacuum, field adjoints and translations, Hilbert norm totality,
the action of the central Lorentz element on labels and graded spacelike
locality. Vacuum uniqueness and the full SYM hypothesis are absent.

## Argument

[Projection](AmProject.lean) maps into the smooth domain because every
translation orbit in its range is constant. [Weak escape](AmWeak.lean)
uses the direction and orbit lemmas from the spacetime mixing proof.
Invariance identifies every weak limit by its pairing against the entire
fixed space. No disintegration is needed.

[Parity conjugation](AmTwist.lean) implements the label grading on compact
words. Along one spatial ray [graded exchange](AmCrossWord.lean) applies
eventually to each pair of finite polynomials. Take limits on the two
sides between fixed vectors using [translated adjoints](AmCompression.lean).
Opposite signs for the odd part and its adjoint force two squared norms
to sum to zero, giving [odd vanishing](AmOddZero.lean). The even part
then gives [commuting compressions](AmExchange.lean).

There is a direct proof of abelianness that bypasses a maximality theorem.
For $Y=X^*$ the projected pair $EX\Omega,EY\Omega$ obeys
$$
  \langle EY\Omega,A\Omega\rangle
   =\langle A^*\Omega,EX\Omega\rangle .
$$
[Their norms agree](AmPairNorm.lean). [Cauchy and density](AmNormPair.lean)
extend the norm inequality to arbitrary differences of such pairs, including
the pair $B\Omega,B^*\Omega$ of a bounded weak intertwiner.
Thus approximating the first vector approximates the second one as well.
[AmTestPair](AmTestPair.lean) and [AmApproxIdentity](AmApproxIdentity.lean)
give
$$
  \langle B^*\Omega,A C\Omega\rangle
    =\langle A^* C^*\Omega,B\Omega\rangle .
$$
Only the projected test vectors vary in the limit. The unbounded polynomial
acts on fixed smooth arguments. This yields $BC\Omega=CB\Omega$, and the
vacuum separates products of weak intertwiners.

This stage leaves bounded extension of compressed operators, maximality,
weak closure, isometric lifting and the direct integral to separate arguments.
The result is conditional on continuum inputs. It changes no assessment.

## Verification

Use Lean 4.19.0 with the Mathlib library roots of the gap verifier.

```sh
python3 -I -B -W error abelian.py --sources-only
python3 -I -B -W error abelian.py --jobs 8
```

Pass `--lean` and one `--library` per library root, or `--replay-only DIR`
for matching built objects. This adds [76 declarations](declarations.tsv)
in 32 modules, comprising 63 theorems, 12 definitions and one structure.
Kernel replay checked 2,480 project modules, 10,424 modules with libraries,
73,426 constants and 821 extension declarations. All 42 statement modules
were separately rebuilt with identical bytes. The only axioms reached were
propext, Classical.choice and Quot.sound.
