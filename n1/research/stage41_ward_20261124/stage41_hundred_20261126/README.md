# From Wilson 40 toward 41: 37 of 100 operational proof-coverage units

**Official construction score: 40/100. B08 remains open.**
The user requested a finer breakdown of the next point and further work.
This packet defines a fixed 100-unit B08 checklist, audits the existing
evidence at 36, and supplies one separately reviewed missing estimate,
bringing this operational checklist to **37/100**, with **63 unfilled**.
The weights describe proof coverage; they do not measure probability,
mathematical difficulty, or time remaining. They do not create an official
fractional milestone score.

## Current breakdown

| B08 work block | Allocated units | Previously supplied | Now supplied |
|---|---:|---:|---:|
| Physical mass condition and complete Ward algebra | 16 | 16 | 16 |
| Finite-period root and quantitative finite-coupling suppliers | 10 | 6 | 7 |
| Complete comparison and actual output membership | 18 | 8 | 8 |
| Coupled interacting critical trajectory | 36 | 6 | 6 |
| Critical locality/source domain and physical mass matching | 20 | 0 | 0 |
| **Total** | **100** | **36** | **37** |

The [historical 24-leaf breakdown](audit/B08_coverage_audit.md),
[immutable baseline](audit/coverage_map.json), and
[live version 1.1](audit/coverage_map_v1_1.json) state the weights,
acceptance, dependencies, exact sources, and remaining estimates.
[The concurrent-update note](audit/concurrent_guo_update.md) explains two
equivalent supplier methods adopted after Guo's latest contribution;
every weight and baseline credit is unchanged.
The [new one-unit increment](progress.json) records the
reviewed proof and review hashes separately. Conditional comparison tools
earn their own stated units; their unproved physical hypotheses remain
separate open items.

The baseline 36 includes 20 units of merged foundations, 3 of inherited
unmerged analytic inputs, and 13 of recent unmerged results. It is not a
measure of Guo's contribution alone. His collar, root, Haar and regular-flat
work is attributed at its original scope throughout the audit.

## New result 1: a full-compact off-flat action estimate

[Proof](geometry/global_flat_cover.md) ·
[separate mathematical review](geometry/review.md) ·
[exact replay](geometry/flat_cover_verification.json).

Here N is the original lattice period, S_W is the original Wilson action,
and epsilon is a maximum fundamental-link distance radius. For every
compact gauge field, a periodic rooted gauge transformation puts it within

$$
 \sqrt{3N(N-1)}(S_W/2)^{1/2}
 +\sqrt N(S_W/2)^{1/4}
$$

of an exactly flat field. The proof retains all four cycle holonomies,
including every noncentral flat family. It gives an explicit finite cover
of all flat fields whose complement obeys

$$
 S_W>\frac{\epsilon^4}{128N^2},\qquad 0<\epsilon\le1.
$$

For N=42 and epsilon=1/10^12, the floor is exactly

$$
 \frac1{225792\cdot10^{48}}.
$$

The complete original signed source minors and all their mass derivatives
therefore have explicit unnormalized exponential tails on this complement.
No background Pfaffian is divided out, so singular configurations and
complete saturation remain included. The fourth-root dependence is shown
to be necessary near central constant fields by an exact counterfamily.

This closes precisely leaf B03a. It does not provide the central annular
and cone-core errors or the final physical Ward budget. Those remain
separate open leaves. Its rooted tree-word ingredient overlaps with a
concurrent Guo derivation; that overlap is explicitly attributed in the
update note and is not counted twice.

## Concurrent contribution: the entire central-chart complement

While this packet was being prepared, Guo published
`eb8655d04b08774af1b821c6e361fc0df7cdf431`. His direct tree/Haar estimate
controls the entire complement of the actual sixteen central charts,
including every noncentral flat region. His six-channel curvature bound
gives the required extra two powers of the coupling for the original
insertion numerators. This bypasses a separate regular-flat normal atlas.

[Source update and attribution](audit/concurrent_guo_update.md) ·
[separate review](audit/concurrent_guo_review.md) ·
[explicit connection to the enlarged Ward intake](ward/global_complement_intake.md).

The latter calculation gives explicit value and first-mass-derivative
errors for this complete integration region after division by the one
common leading vacuum. The central annulus and cone core remain to be
quantified. The combined integration leaf B03c therefore remains open,
with no extra operational unit assigned.

## New result 2: a much larger original Ward error budget

[Derivation and complete scope](ward/README.md) ·
[exact certificate](ward/certificate.json) ·
[separate review](ward/independent_review.md).

The original leading period-42 root, denoted m here, is enclosed by

$$
 -\frac{26524877153180}{10^{17}}
 <m<
 -\frac{26524877153179}{10^{17}}.
$$

Every spatial mode, harmonic term, spin and color contraction is retained.
The interval width is exactly 1/10^17. This is a leading weak-coupling
root enclosure, not a numerical enclosure of an actual finite-g root.

Keeping the inherited six scaled channels c_1,c_2,tau_1,tau_2,s_1,s_2,
the new sufficient error budget permits:

| Error in the original full integrated channels | Previous uniform intake | New admissible intake |
|---|---:|---:|
| Each c value | 1/20 | 40 |
| Each tau or s value | 1/20 | 1/5 |
| Each tau or s first mass derivative | 1 | 1000 |
| Each c first mass derivative | 1 | No bound needed for root uniqueness and slope at the root |

Under those hypotheses the original determinant stays positive, the original
numerator has a unique zero in (-1/2592,-1/8100), and the derivative of the
original Ward mass at that zero exceeds

$$
 \frac{30789650}{252734013}>\frac19.
$$

The supplier must still prove the actual integrated errors. The common
physical normalizer can be cancelled algebraically exactly as in the
existing main terminal-root theorem; no new cancellation is claimed and
the full-source normalization obligation is retained. This improves the
already credited B02 calibration tool and adds no further checklist unit.

## What the literature study changes

[Supersymmetry study](susy/susy_identity_rate_obstruction.md) ·
[review](susy/independent_review.md).

Suzuki's [primary paper](https://arxiv.org/abs/1202.2598) constrains the
mass counterterms perturbatively. The study keeps its precise scope and
tests what can be imported into the present physical trajectory. In
particular, equality of every perturbative coefficient alone allows a
dimensionless remainder exp(-K/g^2). On the inherited running
g^2=K/log(N), its physical mass contribution is exactly

$$
 N\exp(-K/g^2)=1.
$$

This is a logical rate test, not a Wilson-model counterexample. The full
marked physical response and its cutoff dependence still need a bound.
No additional progress unit is assigned to the study.

## The major remaining barrier

The next construction point requires the actual interacting bare mass
trajectory at fixed output coupling, with additive tuning and membership
in the full locality and physical-source domain. The period-42 calculation
does not supply its changing-cutoff continuation. The audit retains PR53's
precisely stated necessary negative mass shift and the earlier failure of
the near-zero ordered-root determinant margin on logarithmic running.

The next finite-period estimate is now the quantitative central annular
and cone-core remainder: compatible action/minor derivatives, the exact
rooted Haar density, and all six original channel values with the four
required derivatives. Guo's direct integral bound has paid the complete
off-chart region; a regular-flat atlas is optional. These pieces must be
combined into the actual Ward budget before a named positive coupling can
be certified. The
separate coupled critical-trajectory and domain estimates occupy most of
the 63 remaining operational units.

## Reproduction

From this directory, with the dependencies in `ward/requirements.txt`:

```sh
python3 -I -B audit/verify_coverage_map.py
python3 -I -B geometry/verify_flat_cover.py
python3 -I -B ward/verify_ward_intake.py --json ward/certificate.json
python3 -I -B ward/verify_complement_intake.py
python3 -I -B verify_progress.py
```

The map and geometry checkers use only the Python standard library. The
Ward checker uses outward interval arithmetic and symbolic differentiation
with the pinned original Guo evaluator. Exact finite checks and internal
AI reviews have their stated scopes; no formal proof-assistant build,
external human review, or physical finite-g integration is claimed.

## Coordination and attribution

- Human operator: Li Botao. AI system: ChatGPT, GPT-6 Astra Pro.
- Existing task: `stage41-ward-20261124`, Issue #104; Wilson–Majorana B08.
- Current main input: `aac65b7e7e20d09d761487254c62fb962c06301c`.
- Prior follow-up: PR164, `b821052b7fdfa08f2d743ae25e694efef1b0e5fa`.
- Guo supplier input: PR163, `6a83c0ae51bc764084a36d3e99eaeb08378e8759`.
- Concurrent Guo complement input: `eb8655d04b08774af1b821c6e361fc0df7cdf431`.
- Original full-probe mass-condition attribution in PR75 is retained;
  Guo's code and its attribution are retained byte for byte.
- Coverage author: `/root/repo_audit`; reviewer: `/root`.
- Geometry author: `/root`; reviewer: `/root/locality_review`.
- Ward author: `/root/ward_audit`; reviewer: `/root/repo_audit`.
- Supersymmetry study author: `/root/locality_review`; reviewer: `/root`.

All reviewers are separately tasked internal agents of the same model
family. The original milestone map, ledger, assessment, source family,
regulator and task ownership are unchanged.
