# Paired Wilson cutoffs at fixed period

**Lean draft for Step 14.** No theorem in this directory is
counted in the formal receipt. The input from
[the finite comparison](../connected-cutoff/Matched.md) is from commit
`62c6d14a32668143f848538f35d23903666fc430`. The full lattice application and all of its imports still require a
successful build and axiom audit.

## The quantifiers

The target in [PriceFamily](PriceFamily.lean) first fixes a cutoff $w$
with the stated small support and a preparation $P$. For all sufficiently
large reference inverse couplings $x$ outside a countable set it selects
a common month, shift $d$, two profiles, period threshold and starting
depth. At a given admissible period it selects a single cape, and two
sequences of solutions on the same spine, one sharp and one smooth.
Both have inverse coupling $x$ at level zero. The sequence is chosen
before the retained level $j$, tolerance or observable.

For the smooth solution at top depth $k$, let $u$ be its top inverse
coupling. The actual Wilson parameter is $u-d$. Its divergence follows
from $u\ge\widehat x_k/2$ and the positive slope of $\widehat x_k$.
For every retained level the intended identity is

$$
(e^{u-d}w(1))^{\#\mathrm{cells}}\,Z_j
=\frac{\mathrm{latticeIntegral}(u-d,w,1)}{\mathrm{massIntegral}}.
$$

An arbitrary tame numerator here is still evaluated at the top. Only
the partition function in its denominator has been transported to $j$.

## Why the smooth launch fits the strip

Write $y=\widehat x_{i+1}$. On the strip the bounds on $z$ imply

$$
\frac{527}{1000}y\le \Re z+\Im z\le\frac{1753}{1000}y,\qquad
\frac y2\le\Re z\le 2y .
$$

Both real samples lie in the matched interval. Their regular difference
gives the imaginary part exactly. If $m_i$ is the original smallness
bound at depth $i$, the two costs obey

$$
2\frac{m_i}{4000}\le\frac{m_{i+1}}{1000}.
$$

The two forced components use cosine and sine of the same imaginary
charge. Each has a separate estimate, even when the cutoff can vanish.
The combined dependence is exponential in $z$, and conjugating the
argument exchanges the two complex projections.
[PriceExtension](PriceExtension.lean), [PriceCharge](PriceCharge.lean),
[PriceCap](PriceCap.lean) and [PriceFilm](PriceFilm.lean) implement
these parts.

[PriceRetune](PriceRetune.lean) keeps the branching data and replaces
only the top arrays. It uses the original fixed point construction to
retune the bare coupling. The comparison at each fixed level uses
`Branch.limsup` on the two solutions, with the same month and spine.
It compares $e^{-v_j}$ times the density and $e^{-v_j}Z_j$, with
each trajectory's own offset $v_j$.

## Coupling differences and the normalized retained density

[QuarterRate](QuarterRate.md) derives a comparison at every scale and
explains which periods admit division. [PriceQuarter](PriceQuarter.lean)
uses both endpoint conditions. The cost and relative strip error are at
most $3/(2000\cdot 4^{k-j})$ in their respective units for a sharp
start. The sharp solution in [PriceCourse](PriceCourse.lean) comes from
the selected parcel itself. At an elected period and retained level the
smooth compensated partition eventually has at least half of the
positive lower bound that the parcel provides. The comparison then
passes to normalized densities.

## What remains

Even if the draft passes, this comparison leaves open the reconstruction
of renormalized local insertions on the two trajectories, their uniform
bounds at separated points, and the common cutoff limit of those
correlations. The lower bound depends on the elected period and level.
It does not cover every prescribed coupling and every admissible period.
The existence of a positive-type cutoff with the required smooth trace
extension needs its own proof. No mass gap enters.

## Replay

From the repository root choose an empty work directory with enough space
for the pinned dependencies. Reuse an existing setup only with identical
sources.

~~~sh
work=$(mktemp -d)
sh formal/setup.sh "$work"
python3 -I -B paper/notes/retuned-wilson/replay.py "$work"
~~~

For a short check of [PriceRates](PriceRates.lean) alone, add
`--rates-only` to the replay command. It covers the scalar recurrence,
finite summation, vanishing total coupling error, the shift of the bare
inverse coupling and the norm estimate for division. The full replay
additionally requires the paired lattice trajectories and their application.

The script checks the assembled tree against the port, builds the external
dependencies, compiles the needed note modules in a temporary directory
using the original imports and plain Lean, and checks the axiom lists.
The project-wide acceptance commands remain separate.

~~~sh
python3 -I -B formal/receipt.py "$work"
python3 -I -B paper/score.py
python3 -I -B paper/score.py --check
~~~
