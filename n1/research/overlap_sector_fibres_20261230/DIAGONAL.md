# All essentially bounded functions and the full diagonal algebra

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and checks.
The ambient [GoT](../gap_of_theory_20261227/README.md) theory is by Hope7Happiness and Claude Opus 5.6.
The source is [Schedule and sectors, Theorem 3, equation (4) and the dominated-state assertion](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L95-L126),
blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de.

## Result

Let $S$ be the full weak commutant on $\mathcal H$, let $X$ be its compact
Hausdorff spectrum with the Borel probability measure $\mu$ of the vacuum, and let
$g:S\to C(X,\mathbb C)$ be the isometric star isomorphism.
The [square-integrable realization](../overlap_sector_spectrum_20261230/CyClaim.lean) is an isometry $U$ of
$L^2(\mu)$ onto the invariant subspace, taking the constant one to $\Omega$
and representing $B\in S$ by multiplication by $gB$.

[SectorLInfinity.supplied](LiEnd.lean) starts with any such realization,
the [seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean) and grading
hypotheses. [SectorLInfinity.construct](LiEnd.lean) instead uses the cyclic
theorem as a premise. [SectorLInfinity.from_model](LiEnd.lean) applies it
to a supplied [spectrum model](../overlap_sector_spectrum_20261230/GsClaim.lean). The cyclic theorem's
statement is the only imported cyclic module.

Every essentially bounded complex function $f$ has a unique continuous
representative, and there is a unique $B\in S$ with $gB=f$ almost everywhere.
[The norm](LiComplete.lean) is exactly the essential supremum. This gives a
[unique linear isometric equivalence](LiIso.lean) from $L^\infty(\mu)$
to $S$. The [operator laws](LiCalculus.lean) identify the unit, multiplication
and complex conjugation through pointwise equalities almost everywhere. They
also intertwine the action of every multiplier on $L^2$. An operator is
positive with norm at most $c$ exactly when its representative is real and
lies in $[0,c]$ almost everywhere, for $c\geq0$. A real measurable function
in any closed bounded interval almost everywhere has a [continuous real
representative](LiPositive.lean) in that interval at every point.

[The dominated-state formula](LiDensity.lean) with a unique continuous density
is equivalent to the version with an almost everywhere measurable density
unique up to null sets, with the same bounds and integral against every
lifted polynomial.

## Construction

For a bounded measurable multiplier $f$ the operator
$U M_f U^*$ and its adjoint have range in the invariant subspace.
Every element of the compressed algebra acts there by scalar multiplication,
so it [commutes](LiCorner.lean) with this new operator. Maximal abelianness
in the supported algebra places $U M_f U^*$ in the corner. The
[isometric lift](LiDiagonal.lean) produces $B\in S$. Evaluating on the
constant one proves $gB=f$ almost everywhere. This argument avoids any
additional density or disintegration assumption. Full support extends closed
conditions from almost everywhere to the whole spectrum.

## Events and projection-valued measure

[Every set measurable in the completion](LiBorel.lean) agrees modulo null
sets with a unique clopen set. The indicator determines an orthogonal
projection $P(A)$ on the **whole** Hilbert space, with vacuum expectation
$\mu(A)$. The [Boolean laws](LiBoolean.lean) identify complements,
intersections, equality modulo null sets, order and countable joins.
All idempotents come from clopen sets. The values of $P$ on sets outside
the completion are immaterial.

[Strong countable additivity](LiAdditive.lean) holds on every vector for any
countable family of pairwise almost disjoint events. Finite remainders are
projections whose vacuum expectations tend to zero. The
[convergence lemma](LiStrong.lean) moves a polynomial onto the bra, uses the
totality of the local core twice and turns weak convergence into strong
convergence for these projections.

[Closures of open sets](LiHull.lean) are open and differ from the original
sets only by a null set. Positive point masses are exactly the isolated
points. [Every positive event](LiSplit.lean) either represents one point
modulo null sets or admits a clopen cut into two positive pieces. In
particular, the latter holds throughout when the measure has no point masses.

The [standard Borel model](BcrEnd.lean) and [Hilbert section theorem](GnGlobalEnd.lean) address the scalar measure algebra and the section completion separately. Decomposable unbounded fields and charges remain open. No vacuum uniqueness or absence of atoms is assumed for the identification.

The statement modules are [LiClaim](LiClaim.lean), [LiSets](LiSets.lean), [LiPvmClaim](LiPvmClaim.lean), [LiTopology](LiTopology.lean), [LiOpsClaim](LiOpsClaim.lean), [LiDensityClaim](LiDensityClaim.lean) and [LiTarget](LiTarget.lean). The entry is [LiEnd](LiEnd.lean).
