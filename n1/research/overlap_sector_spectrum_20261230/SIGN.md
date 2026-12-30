# The charge-two sign on the spectrum and a test for inequivalent fields

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and checks.
The ambient [GoT](../gap_of_theory_20261227/README.md) theory is by Hope7Happiness and Claude Opus 5.6.
The source is [Schedule and sectors, Theorem 4(c)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L145-L154),
[the symmetry argument](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L460-L479)
and the [limit in (5)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L114-L121),
blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de.

## Spectrum and sign

[SectorSign.signed](SiSign.lean) takes a compact Hausdorff space with its Borel
sets, a star subalgebra $S$ consisting of the full weak commutant, an isometric
star algebra isomorphism $g:S\to C(X,\mathbb C)$ and a regular probability
measure reading out the vacuum state. The symmetry input says that any
state-preserving star automorphism of $S$ is represented by a unique
measure-preserving homeomorphism. The field inputs are the seed, grading, old
charges, old-word totality, invariance of the old vacuum functional and the
energy bound. These are exactly the operator construction inputs in
[GaSource](GaSource.lean). [SectorSign.sign_model](SiEnd.lean) retains the
other properties of a supplied [spectrum model](GsClaim.lean).
[SectorSign.from_spectrum](SiEnd.lean) takes the spectrum theorem as a premise,
so it can be applied to a separate proof of that theorem.

[FieldMap](SiClaim.lean) identifies the continuous functions $\rho_V$ by
requiring that $g^{-1}(\rho_V)$ be the full lift of the compressed $z_V$.
[SectorSign.fields](SiField.lean) proves existence and uniqueness of this
linear map. [SectorSign.read_values](SiRead.lean) gives its sup norm
$\|z_V\|$, adjoint law, all vacuum moments and
$$
 \int |\rho_V|^2\,d\mu=\|z_V\Omega\|^2,
 \qquad z_V\ne0\ \Longleftrightarrow\ \mu\{\rho_V\ne0\}>0.
$$
The proof uses separation by the vacuum and works without choosing a fiber.
[Mixed moments](SiMixed.lean) also agree with the matrix elements of powers.

[Restriction of the conjugation](SiAuto.lean) gives a star automorphism of
$S$. [SectorSign.transport](SiTransport.lean) produces the unique induced
measure-preserving homeomorphism $\sigma$, proves $\sigma^4=1$ and gives
$\rho_V\circ\sigma=\rho_{\gamma V}$ for every old label. The
[conclusion](SiTarget.lean) includes preservation by the inverse and the
pointwise equality $\rho_\varphi\circ\sigma=-\rho_\varphi$. All mixed
moments of odd total degree vanish.

## Distinguishing sectors

If $\rho_\varphi$ is nonzero on a set of positive measure,
[SectorSign.pairs](SiExchange.lean) gives a measurable partition of its
nonzero locus into two sets of equal positive mass exchanged by $\sigma$.
Every value on one side differs from every value on the other. A
[second choice](SiOpen.lean) gives two open sets with the same separation
and exchange properties. [A pair](SiChoose.lean) of the form $x,\sigma x$
can be chosen outside any prescribed null set, with distinct values.

[SectorSign.distinct](SiDistinct.lean) concerns two actual GoT theories,
possibly on different Hilbert spaces. [PureValue](SiSector.lean) requires
the seed, grading, a unit vacuum spanning the invariant subspace and a common
vacuum value for the distinguished field on all compact tests of integral one.
Different values force **every bounded weak intertwiner of that one field to
vanish**. Only matrix elements on the local cores are tested. No preservation
of the vacuum, translations or smooth domains is required of the intertwiner.
This excludes any unitary implementing that field on the smooth domains.

The proof derives [the distant limit](SiFar.lean) from the
[purity theorem](../overlap_sector_values_20261230/PuEnd.lean), applies the
same compact normalized real test translated along a spatial ray in both
theories, and compares [two limits of each matrix element](SiScalar.lean).
Two applications of density give the operator equality.
[SectorSign.realized](SiExchange.lean) combines this with the sign. For any
family of theories satisfying the stated pure-value condition almost everywhere
it gives both a pair of inequivalent theories and two disjoint sets of equal
positive mass whose members are pairwise inequivalent across the sets.

The spectrum is a compact probability model. No standard Borel identification,
construction of a direct integral of theories or proof of nonzero condensate is
included here. Claims about pure theory fibers require the indicated
almost-everywhere realization. No score change is asserted.

## Checks

Lean 4.19.0 at trust level zero checked 20 modules without warnings. All
[46 declarations](declarations.tsv), comprising 27 theorems and 19 definitions,
reported only propext, Classical.choice and Quot.sound. The independent
statement modules are [SiClaim](SiClaim.lean), [SiSector](SiSector.lean),
[SiPairs](SiPairs.lean) and [SiTarget](SiTarget.lean). The entry is
[SiEnd](SiEnd.lean). See the [joint kernel replay](README.md#verification).
