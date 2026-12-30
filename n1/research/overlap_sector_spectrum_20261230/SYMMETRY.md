# Finite chiral symmetry on the vacuum Hilbert space

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and checks.
The ambient [GoT](../gap_of_theory_20261227/README.md) theory is by Hope7Happiness and Claude Opus 5.6.
The source is [Schedule and sectors, Theorem 4(c)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L145-L154),
[the symmetry argument](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L460-L479)
and [the reduction to fewer fields](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L278-L288),
blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de.

## The statement

[SectorSymmetry.construct](GaEnd.lean) builds a linear isometric equivalence
$\Gamma$, the projection $E$ onto the translation-invariant subspace
and the full Schwartz field values $z$. It fixes $\Omega$, commutes with the
translations and $E$, and satisfies $\Gamma^4=1$. Conjugation normalizes the
weak commutant and the weak closure of the compressed polynomials. It preserves
the vacuum state and sends $z_V$ to $z_{\gamma V}$ on the old labels. In
particular it sends $z_\varphi$ to $-z_\varphi$.

[Input data](GaSource.lean) allow any generating family, including the thirty
old fields. The labels span $M$, a complex subspace. Each generator has an
integer charge $k$, transforms by $\mathrm i^k$, has parity transform in $M$,
and has adjoint in the span of the opposite charge. The label $\varphi$ lies
in the charge-two span. The linear map $\gamma$ is constrained only on $M$.
No symmetry for the other labels is assumed or deduced.

The [old compact words](GaClaim.lean) on the vacuum must be total, with
invariant vacuum expectations. The [seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean)
provides the forward spectrum, a cyclic translation-invariant vacuum, field
adjoints and translation covariance. Graded locality and parity covariance
supply the commutative compression theorem. The
[energy bound](../overlap_sector_values_20261230/VaClaim.lean) is used to
construct $z$. Statements referring to a supplied $z$ use its defining identity
instead. Derivation of the input family and its invariance from the lattice,
construction of a field theory and the representation on a space of sectors are
separate questions. No vacuum uniqueness or score change is assumed.

## Proof and consequences

* [Reflection and the field adjoints](GaExpectation.lean) turn invariance of
  vacuum words into invariance of the two-word Gram form.
  [Polarization](GaNorm.lean) gives the equivalent condition of norm invariance
  for all finite superpositions. [Extension through the null space](GaComb.lean)
  uses the bounded factorization theorem. Totality and the fourth power give
  [a unique unitary](GaUnitary.lean). It [intertwines](GaField.lean) old compact
  insertions on all smooth vectors.
* The [reduction to fewer fields](GaFewer.lean) proves equality of the weak
  commutants. A [parity-averaged algebraic retraction](GaRetract.lean)
  reindexes the fields and their adjoints. Both algebras of compressed
  operators are maximal abelian on the same space of invariant vectors.
  Inclusion gives equality, and uniqueness of the lifted operator then gives
  the result on the whole Hilbert space.
* [Conjugation](GaAlgebra.lean) is an isometric star automorphism and
  [preserves the lift](GaNormalize.lean). [Field covariance](GaValues.lean)
  uses one normalized compact test. [All odd moments](GaOdd.lean) and the
  mixed moments with odd total degree vanish. This also holds for the
  [full lift](GaLift.lean). The [selection rule](GaSelectionRule.lean) applies
  to any ordered word of eigenfields whose eigenvalues have product different
  from one.
* A nonzero $z_\varphi$ gives a [second invariant vector](GaSecond.lean)
  $z_\varphi\Omega$ orthogonal to $\Omega$. For any Schwartz test of integral
  one, the [two-point function](GaDistant.lean) of the associated field
  vector against its translate tends to $\|z_\varphi\Omega\|^2$ as the
  Euclidean norm of the real translation tends to infinity. This number is
  strictly positive exactly when the odd value is nonzero.

## Checks

Lean 4.19.0 at trust level zero checked 31 modules with no warnings.
[All 107 declarations](declarations.tsv) reported only propext, Classical.choice
and Quot.sound. There are 75 theorems, 28 definitions and four structures.
The independent statements are [GaClaim](GaClaim.lean), [GaCommutant](GaCommutant.lean),
[GaLaws](GaLaws.lean), [GaSource](GaSource.lean), [GaNormClaim](GaNormClaim.lean),
[GaLiftClaim](GaLiftClaim.lean) and [GaObservable](GaObservable.lean).
The entry is [GaEnd](GaEnd.lean). See the [joint kernel replay](README.md#verification).
