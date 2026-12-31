# A vacuum law without a multiplicity bound

The [Step 21 discussion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/be3088e770458fa40ab17d97342285eb4f14c978/paper/main.tex#L291-L295)
asks for a law of sectors and for transfer of the equations to almost every
sector. Here is a criterion directly on the aggregate boundary moments.
It uses the commutative algebra of compressions to translation-invariant
vectors. Neither an extreme-point classification of Euclidean states nor
a finite list of phases is needed.

## Statement

Fix the actual signed regulators $L$. Write $D$ for the ordered table given by
the regulator limit and $m$ for its reconstructed word numbers. All the
ingredients of the following tests are scalar functions of this table.

* Require `L.Converges`, [regularity](ChargeLimit/FullRead.lean) of $D$ and
  [spectral moments](ChargeLimit/MomentKernelChoice.lean) of $m$. These are
  the same tests as in the finite-rank route.
* For finite formal linear combinations of words, write $q(v)$ for the
  real part of the adjoint Gram diagonal. Put
  $r(v)=\inf_d q(v-d)$, with $d$ in the intersection of the compact-word
  span and the translation-difference span. Compactness here applies to
  $d$. The vector $v$ may have Schwartz tails.
* [Projected adjoint bound](ChargeLimit/VacuumBounds.lean). For each word
  $w$ there is a finite $C_w\ge 0$ such that $r(w^\dagger v)\le C_w^2 q(v)$
  for every formal $v$. The dagger uses the article's conjugation matrix.
* [Shear test](ChargeLimit/ShearDescent.lean). For every compact word
  $w$, the difference between its spin transform by `Pauli.shear 1` and
  itself can be approximated by the $d$ above in Gram seminorm. Equivalently
  its $r$ is zero.

[`bounded_limit_iff`](ChargeLimit/LawLimit.lean) proves that these conditions
are necessary and sufficient for a probability law of Wightman tables with
the stated signed limits and **essentially bounded individual word readings**.
More explicitly, for every word $w$ there is a finite constant $B_w$ such
that $|m_s(w)|\le B_w$ almost surely. The exceptional set may depend on $w$.
The theorem requires neither uniformity in the word nor a finite-dimensional
vacuum space. At the level of moments,
[`bounded_law_iff` and `compact_law_iff`](ChargeLimit/LawCriterion.lean)
show that the law can be realized on a compact Hausdorff space with each
word coordinate continuous, with the sector axioms almost everywhere.

[`AggregateLimit.bounded`](ChargeLimit/BoundedConstruction.lean) derives
the criterion from the earlier finite-rank hypotheses. Conversely no
finiteness conclusion forms part of this result. Existence of a general
law in the article does not itself include a bound on each word.

## Why the construction works

1. **Identify the infimum.** In the GNS realization, write $P$ for the
   orthogonal projection onto the translation-fixed subspace $K$ and
   $[v]$ for the image of $v$. Then $r(v)=\|P[v]\|^2$. For the lower
   bound $P$ kills translation differences. For the upper bound
   approximate $[v]-P[v]$ by translation differences, then approximate
   each such difference by one in the compact-word span. The two
   successive limits in [`all_costs`](ChargeLimit/VacuumBounds.lean)
   also cover noncompact $v$.

2. **Handle domains before compression.** The row bound gives a bounded
   map $A_w:K\to H$ by Riesz representation of
   $\langle x,w^\dagger p\rangle$ on the polynomial domain. Thus
   $\langle A_w x,p\rangle=\langle x,w^\dagger p\rangle$.
   This definition does not require $x$ to belong to the domain of $w$.
   [`rows_iff`](ChargeLimit/VacuumBounds.lean) and
   [`family_iff`](ChargeLimit/VacuumMaps.lean) give both directions.
   [Barrelledness](ChargeLimit/OperatorBarrel.lean) gives separate
   operator-norm continuity in Schwartz slots.

3. **Compress and commute.** Set $C_w=P A_w$. Graded locality at large
   spacelike translations and passage through the projection give the
   [compressed swap](ChargeLimit/MatrixCommute.lean). The intermediate
   graph estimates are used on projected compact vectors. Those vectors
   span a dense subspace of $K$. An odd compact word paired with its
   adjoint gives a sum of two nonnegative squared norms equal to zero.
   Thus its compression vanishes. Even compact words commute after
   compression. Separate continuity extends commutation to all words.
   The [adjoints](ChargeLimit/MatrixAdjoint.lean) are finite linear
   combinations of the same compressions.

4. **Preserve positivity.** An important distinction is
   $C_{u^\dagger v}=A_u^*A_v$. Inserting another $P$ between these factors
   would change the formula. The [mixed pairing](ChargeLimit/MatrixPairing.lean)
   and [formal product](ChargeLimit/FormalMatrix.lean) prove the identity
   for finite sums with independent vectors on the two sides. Hence a
   character evaluated on $C_{v^\dagger v}$ is nonnegative. Locality,
   linearity and antisymmetry pass through polynomial identities on the
   original domain. Conjugating the one shear by the diagonal spin
   matrices gives arbitrary upper shears. The opposite shears and the
   elementary matrix factorization then give invariance under every
   spin transformation on $K$. This is the role of the extra shear test.

5. **Construct the probability.** Take the commutative unital
   [bicommutant](ChargeLimit/JointAlgebra.lean) and its character space.
   The Gelfand transform and [Riesz representation](ChargeLimit/JointMeasure.lean)
   of the unit vacuum vector state give a probability measure there.
   At a character $\chi$, put $m_\chi(w)=\chi(C_w)$. Linearly extend
   word readings to finite sums. The [two identities](ChargeLimit/CharacterLaw.lean)
   used in the proof are
   $$
   \int m_\chi(w)\,d\mu=m(w),\qquad
   \int |m_\chi(v)|^2\,d\mu=\|P[v]\|^2=r(v).
   $$

6. **Obtain one conull set.** The [spectrum transfer](ChargeLimit/LocalMoments.lean)
   uses positive squares, countably many compact words and a countable
   dense set of tests outside the cone. A sector may initially have a
   larger invariant projection than the vacuum component. The squared
   excess on a word is nonnegative. Its mean is bounded by arbitrarily
   small numbers by approximating $r$ with individual aggregate costs.
   [`WordMean.sharp`](ChargeLimit/SharpVariance.lean) avoids assuming
   measurability of an infimum over an uncountable set or making a
   measurable choice of approximants. Intersect the resulting conull
   sets on a countable test family, then use separate continuity and
   [`sharp_ergodic`](ChargeLimit/SharpVacuum.lean). This proves vacuum
   uniqueness in [`disintegrate`](ChargeLimit/Disintegration.lean).

## Necessity and the two directions of averaging

For **any** ergodic law with integrable word readings,
[`WordMean.fixed`](ChargeLimit/MeanProjection.lean) gives
$r(v)=\int |m_s(v)|^2\,d\mu$. The inequality from below uses invariance
and Cauchy–Schwarz at each $d$. For the other inequality take finite
translation averages. The difference from $v$ belongs to the difference
span. First let the quadrature converge and then enlarge the averaging
radius. Dominated convergence uses the integrable Gram diagonal of $v$.
No uniform rate of ergodic convergence is needed.
Invariance now gives the shear test. To get the row bound apply
$|m_s(w^\dagger v)|^2\le q_s(w)q_s(v)$ and use the essential bound on
the finite expansion of $q_s(w)$.
See [`WordMean.bounds`](ChargeLimit/LawBounds.lean).

The following interchange argument uses only **integrability** of individual
words. It applies beyond the bounded-law case.

* At a single Schwartz slot the sector readings define an $L^1(\mu)$-valued
  linear map. Its norm sublevels are closed by Fatou. Barrelledness gives
  [continuity](ChargeLimit/IntegralForm.lean). The same argument proves
  [temperedness and the spectrum condition](ChargeLimit/MeanFields.lean)
  of the mean, using positivity of the energy forms for the latter.
* The vector-valued [Schwartz kernel theorem](../schwartz_kernel_20261230/SchwartzKernel/Kernel.lean)
  thus gives an $L^1$-valued joint distribution. Its representatives
  agree with the individual scalar distributions on products.
  [Density](ChargeLimit/MeanDensity.lean) and subsequence convergence
  almost everywhere extend equality to each fixed test. Composing with
  integration gives precisely the [distribution of the mean](ChargeLimit/MeanKernel.lean).
* For a compact test supported in the strict chamber, the cut Fourier
  exponentials can be chosen locally continuously. The constraints to
  reproduce each spectrally supported pairing and vanish where the test
  vanishes are convex. A partition of unity in parameter space gives a
  continuous compactly supported family of Schwartz functions.
  [`wick_test`](ChargeLimit/WickTest.lean) integrates this family in the
  Schwartz topology. This supplies a single joint test for every sector
  and the aggregate, so [`WordMean.euclidean`](ChargeLimit/MeanWick.lean)
  follows with no common pointwise bound on analytic continuations.
* In the reverse direction, the ordered readings supply
  [measurability of all boundary words](ChargeLimit/MeasuredWords.lean)
  by the convergent decoder for compact words and one-slot approximation.
  Under individual absolute integrability, reconstruct the mean as above
  and use uniqueness of the ordered boundary table.
  [`signed_mean_iff`](ChargeLimit/Barycenter.lean) states both implications.

## Returning to the article

For an integrable law, [`Matches.represents`](ChargeLimit/MeanWard.lean)
identifies the common ordered Ward tests with the finite hierarchy of
sector means. The shared coefficient triple remains a restriction. Given
the [separated bounds](ChargeLimit/SeparatedSD.lean), running follows in
almost every sector. The common fit attains the compact Ward identities
and the vacuum cost simultaneously. The charge theorem then supplies the
physical operators. [`bounded_suffices`](ChargeLimit/LawConstruction.lean)
ends in `Paper.SuperYangMills`. [`Free.bounded_subsequence`](ChargeLimit/BoundedConstruction.lean)
also accepts comparisons on the actual finite lattices, with the other
tests required on convergent subsequences.

These implications do not derive the row estimate, the shear test, or
the other continuum estimates for the proposed lattice action. They
specify what has to be checked and where each check enters the proof.

## Starting with an operator realization

There is a second entrance to this argument, useful when reconstruction
has already produced one theory $T$ with all the axioms except uniqueness
of the vacuum. [Unseparated](ChargeLimit/Unseparated.lean) spells out this
hypothesis for the actual multiplet in `Paper.Target`. Its vacuum vectors
are normalized as in the article. It need not be an irreducible theory.
Two checks on the translation-fixed subspace $K$ suffice.

1. Require $K$ to lie in the common field domain. This holds, for instance,
   if the domain contains every translation-smooth vector. The formal
   adjoint of each reversed word is then defined on $K$. Its restriction
   is closed as a map into the original Hilbert space, so it is bounded
   by the [closed graph theorem](ChargeLimit/VacuumDomain.lean). This is
   enough for the projected adjoint bound.
2. For each $x\in K$, require differentiability at zero of its orbit
   under the real one-parameter shear. In
   [regular_iff](ChargeLimit/ShearRegular.lean), uniform boundedness
   controls the difference quotients along the sequence of shear
   parameters obtained by conjugating the unit shear by boosts.
   The unit shear consequently acts as the identity, which forces the
   whole spin group to act trivially on $K$. The converse is immediate.
   Translation smoothness by itself was not used to infer spin smoothness.

[Unseparated.resolve](ChargeLimit/Resolution.lean) gives a probability
measure on a compact Hausdorff space with an
[OperatorLaw](ChargeLimit/OperatorLaw.lean). The field labels and
transformation rules remain those of the article. The measures of
individual points need not be positive. Every output theory satisfies
`Paper.IsWightman` on its word domain, including vacuum uniqueness.
One good representative replaces all exceptional fibers.

* [Part integrals](ChargeLimit/PartVector.lean) of word readings are
  realized in the original Hilbert space by translation-invariant vectors
  in the original domain. The vector for the whole space is the vacuum.
  The proof bounds the functional by Gram Cauchy–Schwarz before applying
  Riesz representation.
* Every [polynomial equation](ChargeLimit/SectorEquations.lean) on the
  original domain persists on every output word domain. Pair a difference
  between two arbitrary words, move the left word across with the formal
  adjoint and evaluate the resulting identity at a character. This
  works simultaneously for all coefficients and Schwartz tests.
* Continued functions average in the whole tube and obey uniform bounds
  on compact subsets, for each fixed field list. Use
  [continuous tube tests](ChargeLimit/TubeSection.lean) and the kernel
  taking values in the [commutative algebra](ChargeLimit/CharacterKernel.lean).
  The smeared ordered readings average too.

Compare the [Step 21 statements in TargetReconstruction](../target_reconstruction_20261230/TargetReconstruction/Statements/Sectors.lean).
Here the label set is the concrete one, and the sector domains are
algebraic word domains. We do not assert the general result for arbitrary
label modules or preservation of a larger smooth domain in each sector.
