# From weak forms to the common smooth domain in a mixed vacuum

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
The field language is [GoT](../gap_of_theory_20261227/README.md) by Hope7Happiness and Claude Opus 5.6.

## Statements and inputs

[Schedule and sectors, Theorem 2(b,c)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L79-L89)
uses a commutant defined by forms on local vectors. Its [proof of (c)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L261-L276)
passes to a translation invariant vector and then to an operator relation on a common domain.
[MixedVacuum.identify](AmEnd.lean) formalizes this passage, dropping the
unique vacuum used for [sector scalarity](../overlap_local_commutant_20261230/README.md).

For a supplied theory, [Seed](AmClaim.lean) asks for the forward spectrum, a
translation invariant marked vacuum, the field adjoint and translation laws,
and density in Hilbert norm of the linear span of compact field words on the
vacuum. No graded locality, energy bound for a field, vacuum uniqueness,
irreducibility or mass gap premise enters the statement.

For a bounded complex linear operator $B$ the following are equivalent.

1. The single compact field tests of [Single](../overlap_local_commutant_20261230/IrFields.lean)
   hold between local vectors.
2. The same weak commutation holds for all compact field polynomials, including
   sums and the empty word, with the formal adjoint on the bra.
3. There is a translation invariant smooth $b$ with $BA\Omega=A b$ for every
   such polynomial $A$. The empty word forces $b=B\Omega$.
4. $B$ maps the common smooth domain to itself and $BA v=AB v$ there for each
   such polynomial $A$.

Any of these implies commutation with all spacetime translations.
[Separating](AmClaim.lean) says two such operators agreeing on the marked
vacuum agree everywhere. These are equalities on the stated domain. They do
not assert strong commutativity of spectral projections of unbounded closures.

## Proof

[Adjoint pairs](AmPaired.lean) and [conjugation](AmStar.lean) give the
polynomial test also for $B^*$. For [translated coefficients](AmCoeff.lean),
the [opposite cone lemma](../overlap_local_commutant_20261230/IrOpposite.lean)
forces [invariance](AmInvariant.lean) of $B\Omega$.
[Fixed vectors are smooth](AmFixed.lean). Testing on the [local core](AmCore.lean)
then gives the formula in item 3. [Covariance](AmTranslate.lean) follows
by totality and implies that $B$ and $B^*$ preserve smoothness.
To [extend to every smooth ket](AmStrong.lean), move the bounded adjoint to
a local bra, apply the core identity to it and move the formal adjoint back.
This uses Hilbert norm density only. There is no limit of an unbounded
operator along an uncontrolled sequence.

[The converse](AmConverse.lean) uses the fact that one extra compact field
keeps a vacuum word local. [Products](AmProduct.lean) preserve item 4. This
stage leaves compression to the invariant subspace, abelianness, the
diagonal algebra and direct integral construction open. It supplies no
lattice realization of the inputs and changes no assessment.

## Verification

Use Lean 4.19.0 and the Mathlib roots of the base gap verifier. Run

```sh
python3 -I -B -W error weakforms.py --sources-only
python3 -I -B -W error weakforms.py --jobs 8
```

Pass `--lean` and repeat `--library` for each library root. With an existing
matching build, `--replay-only DIR` uses the supplied objects and rebuilds
the statements independently. Both entry types are checked against
[AmClaim](AmClaim.lean). The layer contains 16 modules and
[38 declarations](declarations.tsv), comprising 32 theorems, five definitions
and one structure. The cumulative replay checked 2,448 project modules,
10,392 modules with libraries, 73,329 constants and 745 extension declarations.
All 40 statement modules were rebuilt apart and matched byte for byte.
The only axioms reached were propext, Classical.choice and Quot.sound.
