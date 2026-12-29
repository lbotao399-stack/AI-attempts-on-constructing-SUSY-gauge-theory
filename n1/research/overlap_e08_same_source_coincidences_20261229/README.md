# Individual measured fermion assignments beside coincident original breakings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## Result

Take the original adjoint Majorana
half-overlap and the physical product
with **every** label starting at the
fine end $N$. Let any fixed number of
complete microscopic breakings, their
individual parts, either equation and
physical fields of any fixed weight
coincide. Use the same physical local
coefficients on each sublist, including
the numbers. Apply the stated measured
incidences to the original arguments
before any physical profile derivative.
Keep the entire centered exterior output
and the history from a fixed level
$t$ through zero. A measured assignment
$\lambda$ specifies the elementary
fermion sites, widths, pair choices,
births and polarizations as in
[Measurements](measurements.md).
The assignment includes its weight.

**One can compare before summing
these assignments.** For a bounded
fixed physical graph $W_0$ and a
bounded smooth test set, write $U$
for this measured coefficient, $\mu$
for its elementary comparison and
$V_N$ for the unmeasured product.
Let $L_N^\flat$ replace each designated
complete breaking by the negative
trace projection $-J_N^\flat$ on the
positive central test difference.
[Agreement (1)](agreement.md) gives
$$
  \sum_\lambda
     \| U_{\lambda,0}(L)-\mu_{\lambda,0}
                        \otimes V_N(L_N^\flat)\|_{\rm TV}
     \le C\left(e^{-c y^{1/40}}+|r_N-1|
                 +|1-q_N^{-1}|+(a_N/a_t)^{1/20}\right).
$$
Thus different bounded Borel functions
of $W_0$ and the retained history
can test **each** assignment. With
$V_N(L)$ itself the bound is the
exponential alone, even on the
larger measured graph. [Normalization (2)](normalization.md)
gives the actual corrected residual
with the original link velocity, and
the sharper result at the calibrated
velocity. [Vertices §4](vertices.md)
shows why the size of a growing
observation matters in the first
display.

## How to read the proof

| Notes | Step to check |
|---|---|
| [Test](test.md) | One coefficient reading on the original exponential, with the finite inverse before forgetting the incidence data |
| [Common](common.md) and [Actions](actions.md) | One clean level for the whole physical group, the remaining scalar including translations, and coincident ordered actions |
| [Sites](sites.md) and [Count](count.md) | Single-site gains in total anchor norm, followed by a nearest-neighbor count with no loss on coincident cycles |
| [Measurements](measurements.md) | The discrete estimate, including the extra path and scalar prescriptions, rays and the order of the small gauge average |
| [Clover](clover.md) | Six-plane transported curvature, reciprocal pairs and cancellation at fixed matching sites |
| [Vertices](vertices.md) | Projected absolute leading sum with cost logarithmic per pair, and a full-graph bound for deterministic reweighting |
| [Rough](rough.md) | Failed plaquette tests on the **whole** inserted rows, including repeated visits to one face |
| [Agreement](agreement.md) and [Normalization](normalization.md) | Complete breaking, ordered current, limiting substitution table, retained scope and relation to the previous reviews |
| [Transport](transport.md) | A finite contact conversion between the two current allocations using the current Ward identity only at physical evaluation |
| [Force](force.md) | Wilson and total derivatives, the two shrinking loops, actual moving column and fixed physical field |

The hypotheses are [Test §1](test.md),
including the cited November estimates
and the common selected massless
schedule. All proofs use the original
vacuum division, including all ranks.
Limits are first in the cutoff at fixed
period, then on the selected local
period reads. The graph operations on
the enlargements are explicit choices,
with no uniqueness assertion.

[Local](../overlap_adjoint_20261205/overlap_local_breaking_expansion_dec29.md)
gives the starting physical coefficients.
[#1577](../overlap_adjoint_20261205/overlap_breaking_measured_coefficients_dec29.md)
proved agreement of the signed limits.
The matter here is the **same-cutoff**
estimate on individual placements,
with that unmeasured coefficient at
$N$. The geometric reductions use
[#1575](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a87913d9d895250cdbb7dbfad95c73c096b4844/n1/research/overlap_e10_measured_gauge_incidence_20261229/README.md).
The independent
[comparison in #1579](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2593e719e58a4e853b3da3c59da8f7c26eb5172d/n1/research/overlap_adjoint_20261205/MeasuredEquations/Comparison/README.md)
treats individual hits in a transposed
gauge variation. The assignment reading
here keeps the full microscopic row
and uses no decomposition into
individual derivatives along a link.

The estimate retains each internal
mixed contraction, the indicated
physical and measured subtractions,
and the signed integration at the
assigned sites. It does not condition
on all eliminated fields. Small gauge
averages can require summing their
own sites. Neither an estimate of
individual divergent physical
counterterms nor spectral matching
at a sharp kinetic window is claimed.
See [Normalization §3](normalization.md)
for the relation to the earlier hold.

The [scope discussion on #1569](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1569#issuecomment-8184170696)
names two limits. For the failed
plaquette estimate at simultaneous
coincidences use Rough (5) here,
with the local incident coefficients
and fixed measured resolution. For
fixed-anchor rays use Measurements
§1 and its entire tube on every
physical argument. The comparison
is at fixed resolution. This is not
a rate uniform in shrinking that
tube. In particular it does not
justify testing every eliminated
link at a fixed site.

Independent review is needed before
any assessment. No grade change.

## Replay

Use the pinned Lean 4.19.0 packages
of the formal project with their
Mathlib objects built. The verifier
checks [sources.txt](sources.txt) in
Git. It uses the main commit above
and the five additional files of
PR #1575 at
**1a87913d9d895250cdbb7dbfad95c73c096b4844**.
If the latter commit is absent from
a local checkout, fetch the PR head
and its history with the first command.
Run from this directory.

~~~sh
git fetch origin refs/pull/1575/head
python3 -I -B -W error verify.py
~~~

The switches `--sources-only`,
`--finite-only` and `--lean-only`
select partial replays. The full run
requires all 77 public reports from
eleven modules, again on one common
import, in a fresh directory at
trust zero. Only the three standard
axioms are permitted.

| Program | Exact check |
|---|---|
| [Letters](check_letters.py) | 77,832 signed CAR words, including 4,666 witnesses against incorrect ordering across blocks |
| [Sites](check_sites.py) | 264,346 assignments, 450 arrow classes, 31,042 collisions, 30 tied cycles and 8,384 exponent tests |
| [Incidence](check_incidence.py) | 192 signed restrictions, 7,584 profile readings, 50,351 partial clover matchings and 1,785 nonempty centerings |
| [Transport](check_transport.py) | 768 coefficients in two noncommuting directions, 360 two-root terms and 510 failures of a frozen contact |
| [Vertices](check_vertices.py) | 52,488 rotation tests, 55 ternary grids, 165 overlap inequalities and 89,440 width pairs |
| [Refinement](Refinement.lean), [Inversion](Inversion.lean), [Profiles](Profiles.lean) | Finite refinements, scalar balance, signed incident inverse and both shifts |
| [Letters](Letters.lean), [CutPrice](CutPrice.lean), [Neighbors](Neighbors.lean) | Coincident ordering, step prices, cycles and the $9/17$ bound |
| [Pairs](Pairs.lean), [Vertices](Vertices.lean), [Assignment](Assignment.lean) | Paired masks, cancellation, rotations, parent counts, reweighting and variation inequalities |
| [Ward](Ward.lean), [Transport](Transport.lean) | Six-part signs, force sums, source changes, exact residual directions and the differentiated conservation identity |

These are finite and calculus
checks. The estimates on the
regulator are written arguments.
For example [CutPrice](CutPrice.lean)
takes the failure bound as input,
[Vertices](Vertices.lean) uses the
rotation identities after integrating,
and [Transport](Transport.lean) uses
the Ward derivative and the equations
of the flow as hypotheses.
