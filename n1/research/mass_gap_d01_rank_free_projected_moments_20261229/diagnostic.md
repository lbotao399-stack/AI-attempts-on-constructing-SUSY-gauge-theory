# What the spatial condition tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/401ff31e12cc2f579e0b2ba52b2d1dea205c90a4).
[Projected moment criterion](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-arbitrary-sharp-composite-residual-projected-moment-criterion-dec29.md)
from [PR 1502](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1502).
The new results below are conditional on the indicated spatial
inequalities. No grade change.

These are finite-dimensional examples for the estimates in
[Blocks](blocks.md). They make no probability claim about
a gauge configuration or the actual law.

## Flat basis vectors can hide a local tied space

Use $n$ sites with two spin coordinates in each sign. Take one
positive height for the whole space and the positive mixed
form $Z=I_n\otimes J_2$ with the real skew unit block. Both
signs admit a site Fourier basis of constant pointwise modulus,
with the opposite transform in the transpose factor. Indeed
$F\bar F^T=I_n$. For any resolved set of well separated sites,
the two-argument norm on distinct sites vanishes. The full
squared norm is $2n$. The space contains every site delta, so
it fails the test even on a single ball. A bound on individual
basis vectors cannot support the inference (3) in Blocks.
The same issue arises when a chosen pair of vectors looks
spread out but their difference is localized.

## Unbounded rank is compatible with the condition

Fix $m_0$. Put $s_0=3m_0+6$. Take $2s_0$ physically disjoint
patches, small enough and far enough apart that each ball of
radius $64h$ can meet at most one. This is possible for a
sufficiently small fixed $h$ at the fixed period. In each
patch embed the same $k$-dimensional complex Hilbert space by
a counting isometry $V_j$. Use the subspace
$$
              v\longmapsto(2s_0)^{-1/2}\bigoplus_{j=1}^{2s_0}V_j v .
$$
Every vector retains at least half its squared norm away from
any permitted union. One can take paired isometries and
even $k$, let $k$ grow with the number of sites per patch,
and use this construction on both signs. Assign arbitrary
positive target heights on paired columns, and use additional
such columns for the intervening band up to the broad cutoff.
The orthogonal complements can be assigned heights above
that cutoff. The test holds with $\nu=1/\sqrt2$, independently
of $k$ and of the spacings. No map to a fixed finite observation
space can be injective for every such $k$.

Within each patch the images are otherwise arbitrary. In
particular, even a vector made of equal point masses in all
these patches obeys the escape bound, although its spatial
inverse-square sum at a charged site is at least
$a^{-2}/(2s_0)$. This distinguishes the hypothesis from
uniform inverse-square control. These examples do not
assert realizability by a Wilson kernel.

## Why the small-rank branch is needed

The old minus columns can exhaust the measured range on
a particular tuple. For example a rank-one mixed matrix
$z v^T$ with a nonzero old component $v_j$ has no signal
left when the new plus row must kill $z v_j$. In paired
coordinates the same example uses one quaternion line
and two old columns spanning its image. Thus one should
test the retained trace (4) or prove its dimensional
hypothesis (2) before applying (3).

In [the numerical test](check_blocks.py) each trial evaluates
the actual trace in (4) after domain compression. On the
fixed seed two of 360 trials lose the lower bound. Both
are below the rank threshold. They are still checked for
the adjoint lower bound using the actual trace, the signed
compression, the high prices and the far-block bound before
inserting (4). The other 358 trials also test the final
rank gain. The matrices are generated directly and these
tests use the relevant old deletion and box masks for each
trial. They do not certify a spatial event for all unions.
