# Referee-readiness score

[Current score](STATUS.md) · [Article](main.pdf) · [Wilson sign correction](occupied.md) · [Longer derivations](details.pdf) · [Check each step](SOURCE-MAP.md) · [Lean dictionary](dictionary.md)

[The target](dictionary.md) asks for **one sequence** of lattices
whose correlations converge to an average over sectors. In almost
every sector the fields must interact and obey the supersymmetry
algebra. No such sequence has yet been constructed in Lean.

| Question | Where to start |
|---|---|
| What do the eight checked steps prove? | [01–04](SOURCE-MAP.md#the-finite-theory-and-the-flow) define the finite theory and prove its identities. [06–07](quadratic.md) concern blocking and fluctuations. [11](sources.md#which-bilinear-is-odd) excludes a mass direction. [24](ward/README.md) gives a lattice identity. |
| Why does the first gap occur at Step 5? | The [Wilson proof](qcd-reflection.md) uses nearest-neighbor hops. For the overlap there is a [negative finite test](reflection-test.md). Its insertion varies with the cutoff. [Step 5](reflection.md#inputs-still-needed-in-step-5) fixes the physical fields. |
| Can the proof on the sharp cutoff supply the smooth target? | [The ordered fermion integrals agree](occupied.md). [The gauge weights differ](gauge-weights.md). The comparison in [Step 14](SOURCE-MAP.md#the-two-limits-and-the-fields) must survive division by both vacuum integrals. |
| Which correlations agree already? | [Odd products and the index test](ordered.md) give exact zeros for both laws. [An index projection](ordered.md#read-an-individual-index-without-an-inverse) separates the surviving terms. |
| Which November claims are independently checked? | [Original lemmas and changes of hypotheses](#which-november-estimates-have-been-checked) · [Commands and two kernel results](verification.md). |
| What counts toward the score? | [Criteria](#the-parts) · [Current receipt](../formal/receipt.json) · [Live-count command](#use). The written route ledger is separate. |

[Check the local evidence in one command](#use). For the formal proofs,
follow the [separate kernel instructions](verification.md#reproduce-the-checks).

Read the [article source](main.tex) with the [supplement source](details.tex).
For a blind reading give the reviewer just the article PDF and
[twenty questions](blind-questions.txt). Keep the answer key separate.

## How to check the finite theory

Read the [comparison with November §§116–118](november.md) alongside the
[definitions in Lean](dictionary.md). The following calculations use the
same two-link hops and positive Berezin exponent as the article.

1. [Choose a cutoff](cutoff.md). Its positive type proves the pure-gauge
   part of reflection positivity. The overlap operator couples arbitrarily
   separated times. [An auxiliary integral](reflection.md) has a local
   generator. Its [vacuum is strictly positive](auxiliary.md) at
   every positive evolution time for every real comparison mass.
   [A negative mass](auxiliary-mass.md) cancels both bilinear means at
   sufficiently large time. The bound is independent of the volume.
   [Passing to the filled state](fock.md) changes the gauge weight.
   Removing the two diagonal factors gives an [explicit lower bound](plane-weight.md)
   with a residual weight near the planes. [Two matrix elements](finite-column.md)
   rule out an exact identification with the occupied state.
   A [surface term](plane-deficit.md) prevents a uniform approximation
   by scalar factors that preserve every positive kernel.
   [Which Wilson modes are filled?](occupied.md) Check the positive
   projection, the two color bases and the seam on every insertion.
   A [negative reflected norm](reflection-test.md)
   rules out exact positivity on all gauge-invariant link polynomials
   at each fixed even period $N\ge4$ and sufficiently large $\beta$.
   Step 5 instead fixes physical fields as the cutoff is removed.
2. [Pass from fine plaquettes to the Wilson gap](regulator.md), then
   [differentiate the local expansion](locality.md).
3. [Compare the two fermion integrals](sources.md). Follow an ordered
   insertion through a zero mode and the change to a block variable.
   The Pfaffian sign is controlled on the support of the weight. Its
   massless value can be zero, while its integral is strictly positive.
   [Which bilinear is odd?](sources.md#which-bilinear-is-odd) Derive the
   subtraction of six and check a coincident product in [Step 11](reviews/b3112c580-step11.md).
   The [left-right bilinear pair](chiral-weights.md) has a strictly
   positive expectation for any two sites, even at coincidence.
   [Sum over the second site](susceptibility.md) to see why a singular
   field can contribute to the numerator after its vacuum has vanished.
   [Delete the entire equal-time slice](time-separation.md). The remaining
   sum exceeds $1/12$ for $N\ge3$. [Removing more slices](time-tail.md)
   gives a nonzero lower bound for every fixed time separation threshold.
   [The growing threshold](moving-times.md) gives the lower coefficient
   $3/\pi^2$ for both laws in a specified range of separations.
4. [Check the index](index-four.md) and the [one-plane twist](twist.md).
   The same [plaquette cap](reviews/common-cap.md) $2^{-30}$ works
   for both and for the two centered estimates below. The overlap
   operator alone needs only $1/1000$.
5. [Integrate the discarded gluino](fluctuation.md) and
   [bound the constrained gauge Hessian](gauge-fluctuation.md).
   These two calculations use the centered maps of Step 6. Compare
   [the exact constraint and the Gaussian penalty](quadratic.md) before
   using either estimate for Step 7.
6. [Hold the two-link products fixed](retained.md). A [flat zero
   mode](flat-modes.md) prevents division by a pointwise vacuum
   coefficient, even with a marked plaquette. After integration,
   [the volume estimate](large-fields.md) controls a positive fraction
   of large plaquettes. [The local estimate](conditional.md) controls
   a specified set when the retained curvature is small. Step 9 also
   needs the complement and the full set of gluino sources.
7. [Vary a transverse wave on both grids](screening.md). The
   [antiperiodic momentum sum](mesh.md) gives the bare logarithm.
   For the gauge term the [endpoint calculation](gauge-endpoint.md)
   bounds the error over the whole interval.
   Step 12 requires both estimates on the same fitted trajectory.
8. [Fit the coupling](tuning.md). Compare the intervals for one input
   and for two. Check the sign of the correction by subtracting two
   consecutive fixed-point equations. The [holomorphic
   solution](tuning.md#how-large-is-the-holomorphic-disk) has derivative
   within $1/799$ of one at every scale when only the prescribed value varies.
9. [Choose one coupling for many periods](selection.md). Check the
   lower point, the exponential moment and the order of the two limits.
   The depth needed for division can grow with the period.

| Statement | Where the transport ends | What is controlled |
|---|---|---|
| [06](../formal/overlay/Paper/Step06.lean) | Center of a cell of side three | Exact composition of deterministic maps. The site Gaussian in part 6 belongs to the initial field. |
| [07](../formal/overlay/Paper/Step07.lean) | Corner of a cell of any integral side dividing the period | Two quadratic forms with penalties, their inverses and determinants at a fixed background. |
| [08–10](main.tex) | The average prescribed at each step of the flow | The joint interacting estimate must include the independent noise of each block step. |

Even at ratio three the gluino coefficients differ. The
[centered row](../formal/overlay/Paper/Transport.lean) has 81 entries
in color blocks, each an orthogonal transport times $1/9$. The
[corner row](../formal/overlay/Paper/GluinoGap.lean) uses $1/81$
and includes the antiperiodic signs on the path. For a fixed spin and
output color the squared norms are $81/9^2=1$ and $81/81^2=1/81$.
Moving the base point by a unitary matrix preserves row norms.
It cannot identify these two averages.

### How close are the two regulators?

After the quadratic gauge terms are matched, the [probability of
satisfying the sharp cutoff](support.md) tends to zero under the stated
scaling. Even [keeping just the matrices used by the fields](readings.md)
leaves a divergent second moment of the normalized change of weight.

The [fraction of small singular values](low-modes.md) goes to zero
as the threshold vanishes after removing the cutoff. The [measured
inverses](valence.md#all-displacements-at-once) have a common limit in
mean square summed over displacements. The [massless susceptibility](susceptibility.md)
is at least $12/97$ for $N\ge3$ by the Lean proof. A [count of walks](walk-bound.md)
gives a written strict lower bound of $5061/5000$ for $N\ge11$ at fine
plaquette cap $1/1000$. The matching upper bound and the comparison
at fixed physical distances are open.

### What must still pass to a sector?

For the continuum statement, [check the two conditions in Step 22](interaction.md).
The theorem scales two Minkowski test functions. The argument in the
article starts from the two-point function at Euclidean time separation.

[Step 28 on Schwartz words](charges.md) derives the matrix-element limit
and the restriction to the target fields from the local charge identity,
the energy bounds and the vacuum equations. The argument does not require
a mass gap. For [the one-plane twist in Step 30](twist.md), compare
the finite index, the free Pfaffian ratio and the interacting ratio.
[When can we divide?](reviews/afae13933-steps05-30.md) Check the vacuum
constants in Step 5 and the order of the limits in Step 30.

The [finite examples](check_finite.py) check factors and signs using exact
arithmetic. Each derivation states where its constants depend on the volume.

## Which November estimates have been checked?

| Source | Calculation | What remains separate |
|---|---|---|
| [§§97 and 103, QCD](qcd-reflection.md) | Raw link reflection, the Berezin minor and the unequal-mass lower bound. Both kernels checked 1,506 original declarations. | The exponent counts fine sites. The [overlap matrix couples white sites](qcd-reflection.md#what-survives-on-the-white-sites-for-the-gluino). |
| [§108, QCD](qcd.md) | The six-flavor fit, optimal errors and positive changes of units in the [frozen statement](qcd.md#where-the-fit-enters-the-frozen-statement) | Existence of the input masses and bounds. With one flavor the loss vanishes identically. |
| [Original SU(5) Lean sources](chiral-source.md) | 2,659 distinct theorems in 167 original modules, compiled separately and replayed in both kernels | The subtraction, time selection and test space in §125 require a separate comparison with the manuscript. |
| [Original analytic proofs](verification.md#the-november-analytic-lemmas) | All 74 theorems in 14 unmodified modules, including the fit, interval comparison and volume selection | These implications require separate estimates of the interacting integral. |
| [(116.4)–(116.5)](gauge-weights.md) | Exact SU(2) remainder and normalized reweighting | [Full laws](support.md) and [laws of the retained matrices](readings.md) separate. Fixed physical correlations remain open. |
| [§116](november.md) | Color factors, cancellations, Wilson gap, locality, pairing | SU(2) permits a mass term by color alone. |
| [§117, phase](frames.md) | Frame law, Pfaffian sign, symmetry and local link derivative in chiral SU(5) | Nonvanishing of the reference overlap. |
| [Adjoint occupied state](fock.md) | Projection, ordered words at zero modes and finite-time spectrum | Uniform bounds after gauge integration. |
| [(118.3)–(118.4)](repair-law.md) | Cyclic coloring and conditional independence | The geometric construction of admissible repaired links. |
| [(118.5)–(118.7)](running-band.md) | Uniform analytic strip, transported projection and compressed pairing | Identification with a running interacting covariance and the SU(5) phase. |
| [(118.11)–(118.17)](transfer.md) | Gauge normalization, stencil inverse, Fock substitution, shared randomness | Uniform interacting estimates for the different map used in Step 6. |
| [§121, screening](screening.md) | Adjoint traces, two lattice spacings and [the bare logarithm](mesh.md) | Uniform bounds on the occupied graph at running scales. |
| [(122.6)–(122.7), gauge field](gauge-endpoint.md) | Angular integral, finite slab correction and cancellation between endpoints | The determinant comparison uses a stationary gauge action and a local chart. |
| [(120.8), (122.1)–(122.2)](tuning.md) | The nested intervals, both telescoping bounds and contraction factors $1/3$ and $1/800$ | The analytic estimates of the one-step map must hold on the entire trial box. |
| [(123.2)–(123.7)](selection.md) | An exponential moment of the logarithmic deficit and common periods for countably many families | The transfer of the physical lower point between regulators. |
| [§125, reflection](reflection.md) | Both two-link crossings and the [normalized comparison under its hypotheses](chiral-source.md#the-estimate-needed-after-division) | The gauge-dependent scalar and the flow with a tuned auxiliary mass. |

[Exact examples for §118](check_transfer.py) test the signs and multiplicities.
[Check the November archive and the two import lists](november.md#checking-the-november-release),
then [replay the proof inputs of Step 2](november.md#how-to-replay-the-proof).
[Compare the compiled definitions](ported-terms.md) to see why the Wilson
gap transfers and the original color action changes.
The [Lean source](../formal/upstream.json) and the informal manuscript
have distinct revisions.

For the finite Ward identity, the common mixing test, and a second-checker
replay of the available Lean steps, see the [Ward supplement](ward/README.md).
It leaves the Step 25 limit and the end-to-end verification score open.

## What 100 means

A reader who knows quantum field theory, but not this repository, can

1. read the theorem in one Lean file written in standard terms,
2. rebuild its proof with one command and see only the three standard axioms,
3. follow the argument in one article, and
4. see who checked each step.

A written proof earns no points in part T, however well it was reviewed.
Two readers used the same PDF and twenty prompts. The
[parent report](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8235969380)
records 20/20. The [separate reading](reviews/663efb847-cold-read.md)
records 19/20, deducting one point because answer 15 omitted the
coupling between distant time slices. Both pass the 90% threshold.
Run `python3 -I -B paper/check_read.py` to check the files and the
second grading record. Neither reader saw the subsequent
[finite counterexample](reflection-test.md).

## The parts

| Part | Points | Criterion |
|---|---:|---|
| **T** Steps in Lean | 30 | One point for each of the 30 steps in [`claims.json`](claims.json) whose Lean theorem is proved without extra hypotheses. |
| **E** End to end | 15 | The target theorem is proved in Lean. All or nothing. |
| **S** Statement | 10 | The target file compiles (2). A reader needs at most 60 definitions and 600 lines to understand it (3). Every definition has a docstring and an entry in the dictionary to physics (2). At least eight tests show that the definitions accept what they should and reject trivial theories (3). |
| **V** Verification | 10 | A clean build from pinned sources is recorded (4). The axiom audit passes (3). A second kernel accepts the export (3). |
| **A** Article | 15 | The article compiles (3). Each of the 30 steps is stated in it exactly once (4). Its status table is generated (2). It has at most 30 pages (2). A reader without other context answers at least 90% of a fixed list of questions from it (4). |
| **O** Order | 10 | At most ten open pull requests, linear from 100 (3). A front page of at most 60 lines without dead links (2). Every research directory is marked as used, superseded or independent (3). The main result has one Lean project (2). |
| **R** Review | 10 | The latest review by another model family accepts the step (5, by fraction). The same from two other families for the target statement (3). No open objection (2, counted once any review exists). |

Rules.

- `score.py` computes the value from files in the repository. Nobody edits it.
- Lean results count only when `formal/receipt.json` records them for the
  current source tree.
- A step whose theorem has a hypothesis that no earlier step proves is not done.
- Changing a criterion needs its own pull request and a stated reason.
- All reviews counted here are by AI models. Human review comes after 100.

## Comparison with the earlier formal proofs

The November column reports the projects' own claims. Compare the
[archive check](november.md#checking-the-november-release) with the
[SU(5) results actually replayed](chiral-source.md#what-the-kernels-checked),
the [analytic checks](verification.md#the-november-analytic-lemmas)
and the QCD checks of [reflection](qcd-reflection.md#what-the-two-kernels-checked),
[the mass fit](qcd.md#what-was-replayed) and the
[frozen reference](qcd.md#the-frozen-reference).

| | YM, QCD, SU(5) proofs (November 2026) | Required here |
|---|---|---|
| End-to-end Lean theorem | yes | yes (E) |
| Independent replay with a second kernel | yes | yes (V) |
| Target readable in standard terms | no: it uses generated names such as `Papal` and `Yoke` | yes, at most 60 definitions (S) |
| Tests that the target rejects trivial theories | stated in prose | proved in Lean (S) |
| One short article tied to the Lean steps | no | yes (A) |
| Supersymmetry: charges, algebra, vacuum | not claimed | yes (T, steps 24–30) |

## Use

Run the [guide check](check_guide.py) from the repository root. With no
argument it checks local links, the thirty article statements, the
dictionary, the recorded reading and the score. To include all finite
examples, install [the dependencies](../requirements.txt) and use
**all**. Neither command builds Lean, writes the score or contacts GitHub.

```sh
python3 -I -B paper/check_guide.py
python3 -I -B paper/check_guide.py all
```

Replace **all** with a single group to repeat one calculation.

| Group | Examples |
|---|---|
| **fields** | [Pair signs](check_finite.py), [moving frames](check_frames.py), [zero modes](check_chiral.py), [ordered products](check_ordered.py), [exterior states](check_fock.py) |
| **measure** | [Cells](check_conditional.py), [interpolation](check_large.py), [low modes](check_low_modes.py), [susceptibility](check_susceptibility.py), [time separation](check_time_separation.py), [growing intervals](check_moving_times.py) |
| **reflection** | [Crossings](check_reflection.py), [auxiliary vacuum](check_auxiliary.py), [comparison mass](check_auxiliary_mass.py), [negative direction](check_holonomy.py), [plane energy](check_plane_weight.py), [exterior readings and surface term](check_finite_column.py) |
| **flow** | [Screening](check_screening.py), [November identities](check_transfer.py) |
| **ward** | [Spinors and contact terms](ward/check_spinors.py), [audit controls](ward/test_audit.py) |

**All** also runs [compiler failure tests](test_compile.py) using small
stand-ins for the compiler. The [verification guide](verification.md#reproduce-the-checks)
gives the separate commands and source revisions for both proof kernels.

Only the following two commands replace the score and the article
table. The second also queries GitHub for the open pull request count.

```sh
python3 -I -B paper/score.py
python3 -I -B paper/score.py --live
```
