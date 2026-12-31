# Fixing the supercurrent from six complex readings

[Nonconservation](ANOMALY.md) · [Charge normalization](NORMALIZATION.md) · [Ward identities](WARD.md) · [Construction](CONSTRUCTION.md)

The six numbers are **derived readings**. Four are of order two
and two are of order three. The latter two use the two basis
currents separately. They require no guessed ratio of their
coefficients. A single successful index suffices. The proof of
existence uses a fixed countable library. The [finite signed
estimator](ESTIMATOR.md) pools that library without selecting
an index in advance.

The results have two scopes.

* An individual interacting supersymmetric Wightman sector
  admits a positive-$w$ representative, unique on the original
  domain. The scalar construction criterion below permits this
  representative to depend on the sector.
* For a signed limit satisfying [`ChargedLaw`](ChargeLimit/WardModels.lean)
  with interaction, one triple works throughout the law. The
  reading and comparison theorems apply to the aggregate table.
  This hypothesis includes bounds for the averaged words.
  Each side of a comparison must supply its own realization.

## The two independent indices

Fix a [`TestFamily`](ChargeLimit/Countable.lean) $B$. A [slot](ChargeLimit/IntrinsicProbe.lean)
specifies a current component $0$ or $2$, a reflected window
from the [countable list](ChargeLimit/WardScope.lean), a derivative
direction $\nu$ and a spectator $F_{\rho\sigma}\lambda_b$.
The two tests are an earlier test $g$ and the reflection of
$\partial_\nu g$ across the separating plane, in the article's
time order. Let $s,t$ be the ordered divergences for the $S,T$
columns, with all Wick factors included.

Every such reading vanishes for a conserved combination. Conversely,
vanishing on just these slots forces each reflected norm to vanish.
Indeed the terms with a bilinear current label have zero row
coefficient, and the adjoint of an odd label has only odd labels.
The [proof](ChargeLimit/IntrinsicSilent.lean) uses the nonzero time
factor on the spectator. The [averaging theorem](ChargeLimit/IntrinsicActive.lean)
then gives conservation almost everywhere. It uses positivity of
continuum reflected norms on the probability law, without positivity
of the signed regulator measure. Hence vanishing for the whole
$T$ column is impossible by [nonconservation](ANOMALY.md).

An independent [channel](ChargeLimit/IntrinsicChannel.lean) chooses
a two-spinor index, a support radius and a member of $B$ at that
radius. Use the numbers from [the operator derivation](NORMALIZATION.md)
\[
 H=\langle v,v\rangle,\qquad E=\langle u,\operatorname{drift}(u)\rangle,
 \qquad C_S=C(1,0),\qquad C_T=C(0,1).
\]
$C$ pairs the response with the compact current commutator on
the upper bilinear. The actual clock and radius are those of
[`singleAt` in `actionWord`](ChargeLimit/BornWords.lean).
In the mean case these are averages of the indicated numbers.
The extraction uses finite linear combinations of compact
boundary words at the specified lengths. [`channel_exists`](ChargeLimit/IntrinsicSignal.lean)
uses positivity of the response norm, countability and the
nonzero connected bilinear. No common lower bound on the answer
in each sector is needed.

A library index is a pair of a slot and a channel. It qualifies
precisely when
\[
                        t\ne0,\qquad H\ne0.
\]
[`sector_good`](ChargeLimit/IntrinsicSectorRead.lean) and
[`good_exists`](ChargeLimit/IntrinsicSignal.lean) prove existence
in the two respective settings. No particular slot is promised
to qualify. The [explicit free reference](REFERENCE.md) remains
useful for a preassigned spin, spectator and scale.

## Linear system, conditioning and comparison

In the order $(s,t,H,E,C_S,C_T)$ the six entries satisfy
\[
 sz+ty=0,\qquad C_S z+C_T y=wH,\qquad E=|w|^2H.
\]
[`System`](ChargeLimit/IntrinsicSix.lean) also records $w\ne0$.
The determinant with the adopted sign is
$\Delta=tC_S-sC_T$. Elimination gives
\[
 z\Delta=twH,\qquad y\Delta=-swH .
\]
Thus every qualified index has $\Delta\ne0$ and the actual
coefficient $z$ is nonzero. With
$p=\bar w/|w|$, the [decoder](ChargeLimit/IntrinsicDecode.lean)
returns
\[
 w_0=\sqrt{\operatorname{Re}(E/H)},\qquad
 z_0=\frac{t w_0H}{\Delta},\qquad
 y_0=-\frac{s w_0H}{\Delta}.
\]
These are $|w|,pz,py$ in the displayed order. Rephasing the actual
charges gives [the same signed law with the decoded coefficients](ChargeLimit/IntrinsicCanonical.lean).
All successful indices agree. [`identify_six`](ChargeLimit/IntrinsicCompare.lean)
allows different libraries and different qualified indices on the two
sides, provided the six numbers agree. Agreement on all ordered
tests at orders two and three therefore suffices with no reference
hypothesis. The [old formula](NORMALIZATION.md) gives the same ratio
whenever its denominator is nonzero, by [`Active.born`](ChargeLimit/IntrinsicForced.lean).

[Continuity at a fixed index](ChargeLimit/IntrinsicStable.lean)
requires only convergence of the six entries and qualification
of the limit. The numerical conditioning can depend on the
denominators. These results give neither a uniform inverse bound
nor reconstruction of higher moments from six numbers.

## Construction statements

| Theorem | Inputs and scope |
| --- | --- |
| [`Intrinsic.word_criterion`](ChargeLimit/IntrinsicWords.lean) | Equivalent to `Paper.SuperYangMills`. Signed all-order limits for a probability law of scalar word functions. In almost every sector check local moments, ergodicity, running of the connected bilinear and the countable Ward equations at the regular decoded triple. The Ward equations imply the spectrum condition. |
| [`Intrinsic.measured_criterion`](ChargeLimit/IntrinsicMeasurable.lean) | Equivalent statement using ordered tables. The positive-$w$ triple is strongly measurable up to a null set. |
| [`Intrinsic.fixed_iff`](ChargeLimit/IntrinsicFixed.lean) | Under `SeparatedSD` for a compact negative-time test of nonzero integral, the common-coefficient `WardLimit` for some triple is equivalent to testing the canonical triple and its regularity. This is a sufficient route to the article target. |

The word test builds the table by the canonical Euclidean transform
of the word function. Its regularity guard means a qualified index,
nonzero determinant, $w_0>0$ and $z_0\ne0$. The [selection rule](ChargeLimit/IntrinsicCanonical.lean)
is a mathematical choice using only order two. It uses a zero
fallback when no index qualifies, which then fails the guard.
The choice itself has no measurability assertion. Instead a
[countable cover](ChargeLimit/IntrinsicCover.lean) and
[agreement on intersections](ChargeLimit/IntrinsicGraph.lean)
prove measurability of the output. The fourth-order non-Wick
clause follows from [the charge and connected bilinear tests](ChargeLimit/WickTarget.lean).

The equivalences isolate remaining obligations. In particular they
supply no regulator sequence with all the stated limits, no
unconditional short-distance estimate and no solution of the
remaining Ward equations.
