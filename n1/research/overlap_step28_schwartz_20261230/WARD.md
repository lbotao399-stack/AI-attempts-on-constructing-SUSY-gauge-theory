# Charges before and after sector resolution

These results address the transfer in [Step 21(b)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8d84b251/paper/main.tex#L291-L295)
for the literal field and charge records of `Paper.Target`.
They use fixed coefficients $z,y,w$ across the entire law. The
[construction assembly](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8d84b251/paper/notes/target-assembly.tex)
describes the intended order of the Euclidean arguments.
All cutoffs in the following tests are on continuum field words.

The [six-entry criterion](ONEFIELD.md) replaces arbitrary spectator
words with vacuum measurements and one-field Gram comparisons.
It includes both a fixed-coefficient and a sectorwise theorem.

## A scalar criterion

Let $m$ be a number for every word in the target multiplet, smeared
with Schwartz functions. [LocalMoments](ChargeLimit/LocalMoments.lean)
requires normalization, positivity of the adjoint Gram matrices, field
linearity, separate continuity, locality, strength antisymmetry and
Poincaré invariance. It leaves spectrum and vacuum multiplicity open.
Let $q_m$ be the real part of the Gram diagonal.

[WardWords](ChargeLimit/WardWords.lean) defines the following operations
in the vector space of finite formal sums of words. Prefix a letter to
insert a field, and use the article conjugation matrix and mirrored test
to insert its adjoint. Insert the explicit linear combination of the
strength fields for a current. For a test supported in the ball of
integer radius $n$, use indices $i=2n+3$ and $j=2(4(i+1))+3$.
The equations $E$ are

* the four smeared divergences,
* the graded action at $i$ on each bilinear minus the prescribed
  variation,
* the sum of the two orders of nested action at $i$ then $j$ minus
  the prescribed translation, for every field and spinor pair,
* the corresponding sum for equal chirality with zero right side.

The outer sign in the nested action is the negative of the inner
sign. The derivative in the mixed right side is the test derivative
with coefficient $2i\sigma^\mu_{\alpha\beta}$, where $i$ in this
coefficient is the imaginary unit. The [generator calculation](ChargeLimit/FieldDrift.lean)
uses a differentiated Hilbert pairing. It never applies an unbounded
field to a derivative of unknown domain.

Require $w\ne0$, vanishing of the real clock reading at the fixed
tile and index 11, and $q_m(E|v\rangle)=0$ for every compact spectator
word $v$. The clock has just two insertions. Its nonnegativity uses
[the spatial box argument](ChargeLimit/Trace.lean), since it is an
off-diagonal reading. No sign condition on an individual unsummed
matrix coefficient is postulated.

[Ward.counted_iff](ChargeLimit/WardCounted.lean) allows all the
tests and spectator letters to run through countable dense families.
At fixed $n$ use [continuity in the varying test](ChargeLimit/WardContinuity.lean).
Then vary one spectator letter at a time. Extra polynomial factors are
handled in their graph seminorms by moving adjoints to the bra.

[Ward.criterion](ChargeLimit/WardCriterion.lean) identifies these
scalar equations with the full compact Ward system in **any** cyclic
realization satisfying `SectorBase`. The [intertwining identities](ChargeLimit/WardEvaluation.lean)
give the norms of the finite insertions. Totality, their adjoints, the
[geometric cutoff identities](ChargeLimit/FiniteTests.lean) and restriction
to the polynomial domain prove both directions. In particular the
scalar tests imply the forward spectrum by [Ward.Tests.spectral](ChargeLimit/WardCriterion.lean).
That implication requires neither an energy estimate on the input list
nor an independently supplied analytic continuation. The number of
spectator letters is unbounded.

[Four orders](SCREEN.md) suffice for the extra selected vacuum
readings when a spectral reconstruction is available. The
finite-lattice version admits moving coefficients throughout.

## Which hypotheses are needed to pass to a law?

1. [WordMean.ward_iff](ChargeLimit/WardMeans.lean) applies to any
   probability mean of local moment lists with each word absolutely
   integrable. The aggregate tests hold if and only if almost every
   list passes the same tests. Average each nonnegative norm square
   and the nonnegative clock reading as finite linear combinations
   of words. Countability supplies a single exceptional set for the
   dense tests. Extend to every test separately in each good fiber.
   Spectrum and ergodicity are not needed for this equivalence.

2. Suppose the output sectors are already Wightman theories on their
   word domains. For the **forward implication alone** one can weaken
   the mean requirement to compact words through order six.
   [Moment.Represents.charges](ChargeLimit/WardDescent.lean) uses
   an actual aggregate theory with `SectorBase` and Ward data. An
   insertion has degree at most three. Pairing it with its own formal
   adjoint gives a nonnegative mean of order at most six, so it kills
   the vacuum almost everywhere. The [separating theorem](ChargeLimit/Separating.lean)
   uses the spectrum condition of the output sector to get the full
   operator identity there. This six-point argument cannot by itself
   be used as the preceding proof of the spectrum condition.

3. In [OperatorLaw.restriction_iff](ChargeLimit/WardReturn.lean), the
   operator realization of the aggregate on its word domain admits
   `Paper.Supersymmetry` with the given triple if and only if almost
   every sector admits it with the same triple. The reverse implication
   uses [all compact word lengths](ChargeLimit/WardAverage.lean).
   First take the finite cutoffs fixed by the supports and then take
   the mean. There is no integral of unbounded charge operators across
   different Hilbert spaces. The sector limits are constructed from the
   current, including their original covariance and adjoint clauses.
   The almost-everywhere statement is for each fixed triple.

## The signed target

[ward_limit_iff](ChargeLimit/WardModels.lean) is a two-way theorem.
On the input side, [WardLimit](ChargeLimit/WardLimit.lean) requires
one converging regulator sequence, one local list with the vacuum
bounds of [LAWS](LAWS.md), the countable Ward tests,
and agreement of the signed ordered limits with the canonical
Fourier–Laplace transform of the list. On the output side there is
a probability law of actual Wightman theories with the same signed
limits, individually essentially bounded word readings, and
`Paper.Supersymmetry` with the common triple. A good model may be
used on the exceptional set.

Adding the two [separated estimates](ChargeLimit/SeparatedSD.lean)
gives [WardLimit.separated](ChargeLimit/WardModels.lean) with
`Paper.Interacting` in every model, then `WardLimit.construct` gives
`Paper.SuperYangMills`. The alternative
[Unseparated.construct](ChargeLimit/OperatorLimit.lean) starts with an
operator realization and uses that same sector resolution in the target.
These are sufficient conditions for the article theorem.
The theorem does not ask for common coefficients or bounded readings.
None of the arguments here proves the required continuum identities
or estimates for the microscopic regulator sequence.
