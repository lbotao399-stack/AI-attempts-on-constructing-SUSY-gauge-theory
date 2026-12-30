# From reflected columns to local polynomial vectors

In the common Hilbert space let $E_b$ be the positive word vectors, $G$
their Gram matrix, $C_t$ the positive-time shifts, $J$ the spatial
coefficients and $M$ the closed span of local polynomial vectors for the
new field. Density of the $E_b$ and density of the local polynomials are
different assertions. The proof connects them in three steps.

## One separated insertion

[GapWords.single](ToVJEnd.lean) treats admitted words of compact basic
letters with nonempty, pairwise strictly time-separated supports. The
earliest letter can occur anywhere in the list. [Peeling](ToVGEnd.lean)
and the [graded interchange](ToVXSwap.lean) keep track of the preceding
letters. Erasing that letter must preserve admission. Shift the remaining
word towards time zero to leave a gap of width $\tau>0$.

[Bulk](ToVJClaim.lean) disintegrates the single insertion inside this
open interval against a family of linear spatial functionals continuous
in time on compact tests. [SimpleProbes](ToVJClaim.lean) requires that for
each basic label and compact spatial test the probes eventually use just
its tensor with a shrinking nonnegative time pulse of mass one, with a
fixed nonzero total coefficient. The [pulse limit](ToVJPulse.lean)
identifies the interior readings with $J$. The coefficient and the
reflection signs enter the rescaled test. For every testing word $i$ the
resulting [column identity](FdLayerClaim.lean) has the form

$$
G(i,b)=\int_0^\tau J(V,f_t)(C_t i,C_{\tau-t}u)\,dt
$$

with $u$ of strictly smaller rank. Here $f_t$ is the spatial slice.
No operator on an arbitrary Euclidean point word is required.

## Why the column lands in the local span

The [orthogonal test](FdLayerSharp.lean) uses the real-time field and
the sharp trace. The sharp form vanishes across $M$ and $M^\perp$ on
positive heat translates of smooth vectors in the two spaces. Smooth
vectors in $M^\perp$ approximate its elements. The two heat factors in
the column correspond exactly to $t$ and $\tau-t$.

The [layer estimate](FdLayerBound.lean) and [extension](FdLayerExtend.lean)
permit testing the column against smooth vectors by approximation from
words. If $E_u$ belongs to $M$, the result is zero against $M^\perp$.
[Induction](FdLayerStep.lean) starts from the empty word and thus puts all
these separated word vectors in $M$. [ordered_total](FdLayerEnd.lean)
is also available for other scalar decompositions with a decreasing rank.

## From separated words to all words

The [coverage test](../overlap_euclidean_energy_20261230/ToVIInput.lean)
uses the original reflection seminorm. It requires approximation by finite
sums of [two kinds of words](FdGapClaim.lean). A word is either separated
as above or has an integral reading with the specified replacement and
bound tests. The [box argument](FdGapEnd.lean) passes from these readings
to separated columns and then to all words.

[regular_letters](FdRegEnd.lean) supplies the second test using only a
continuous kernel on a compact set of configurations for one fixed list
of field types. Its [pair test](FdRegClaim.lean) includes the original
word, normalized boxes and their mixed pairings. Positivity and
completeness give [point vectors](FdRegVectors.lean) and
[Bochner smearing](FdRegSmear.lean). This uses no regularity across a
contact diagonal. The coverage test itself is a remaining input.

## Further results

* [recover](SifRecover.lean) assembles the five vacuum conditions, graph
  approximation and the sector consequences with their extra tests.
  [Loss](SifClaim.lean) bounds the $k$-th energy norm of a field insertion
  by $2^{k+m} C$ times the test mass of order $k+m$ and input energy
  norm of order $k+2m$. The constants can depend on the field label.
* [Heat sandwiches](ToVWEnd.lean) are bounded regularizing operators
  preserving the closed local span. [Adjacent dyadic scales](EbGEnd.lean)
  give a separate gluing criterion for positive-time coefficients.
