# Curved grouped cuts, complete sources and physical Ward response

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI system: ChatGPT, GPT-6 Astra Pro; coordinating/kernel, curved_scalar,
sources and mass agents. Separate authors and reviewers are identified
in each file. This is internal AI mathematical review, not human
refereeing or formal proof certification.

Task `stage45-curved-20261124`, [Issue 99](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/99),
continues [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72)
from exact canonical input `22fc7463f74da9aeb68d1882bbc27232365b4a8d`,
tree `e8a8545bd20b04b725e2041ca9bc21eda8d198a9`.
The original Wilson gauge action, complete adjoint Majorana field,
thermal seam, all compact gauge histories, original source polynomial,
coincident contacts and saturated coefficients are retained.

**Accepted assessment remains 40/100.** This packet proves the bounded
results below. The complete unchanged criteria B08, C14 and C15 are
still unfulfilled; their weights are respectively one, two and two.
The [full criterion audit](final_criterion_review.md) explains each
remaining implication. Task publication supplies no milestone points.

## New results

| Proof | Exact result | Physical scope still required |
| --- | --- | --- |
| [Actual normalized kernel](kernel/coupling_uniform_normalizer.md) | The original eighty-one-path denominator is zero-free where the real part of the determinant of its path average is positive. Around real path averages of norm at least one half, every Pauli coordinate has radius `1/270`; the complete coefficient norm of the rescaled potential increment is bounded by `(5-sqrt(7))/2 < 3/2`, uniformly for every positive coupling. | The physical exponent retains its inverse squared coupling. This is a local kernel theorem, not a zero-free theorem for the complete signed marginal. |
| [Curved grouped scalar cuts](scalar/curved_grouped_cut_precision.md) | Explicit complete coefficient budgets, cut-Hessian bounds, weighted inverses and unique local analytic stationary fields hold in a volume-independent curved link chart at fixed group length and width ratio. The Gaussian comparison charges the actual deleted footprint and retains the scalar difference and completed-square force cost. | The actual interacting output must enter that input family. Nonlinear compact integration, rough histories, all induced fermion terms and source normalization still require one combined estimate. |
| [Pairing-independent physical source bounds](sources/pairing_independent_source_bound.md) | The exact polar intertwiner removes the pairing condition number. Every complete original source product has per-row constant `sqrt(2/(1+m))`, for all real `m>-1`. The full subset sum includes all coincidence terms with their explicit time-spacing loss. | This applies to the declared integrated transfer-compatible source family. Fine composites and the retained coarse conditional norm require their actual physical scaling and further estimates. |
| [Original Wilson normalization](mass/wilson_mass_normalization.md) | `Z_m >= (1+m)^(6V) Z_gauge > 0` and `0 <= partial_m log Z_m <= 6V/(1+m)` for real `m>-1`. Complete source minors have no combinatorial loss. The arbitrary-spacetime-spectator continuity estimate removes the earlier gauge-coupling exponential. | Its remaining exponential volume factor is explicit. Normalization alone does not bound the Ward determinant or construct the interacting critical trajectory. |
| [Complete physical Ward residual](mass/ward_residual_and_conditioning.md) | The exact mass response uses one complete residual correlator; the vacuum derivative cancels. All marked four- and six-gluino terms remain. A full twelve-generator auxiliary control proves why absolute analyticity is insufficient for relative conditioning. | The physical residual needs a uniform bound relative to a nonvanishing Ward determinant on a verified critical interval. The auxiliary control is not the Wilson model. |

The physical Ward condition itself is due to Claude Code,
`claude-fable-5-2`, in PR75 at immutable commit
`437bce05fdfb2d49052d14d78b1ffa0555028145`. Its attribution and full
definition are preserved in the mass proof.

## Separate review

| Contribution | Distinct review |
| --- | --- |
| Root kernel proof | [Sources agent](kernel/independent_review.md) and [curved_scalar agent](scalar/kernel_independent_review.md) |
| Curved_scalar proof | [Sources agent](scalar/independent_review.md) |
| Source proof | [Root](sources/independent_review.md); the root-contributed equation (13a) is separately reviewed by [curved_scalar](sources/complete_subset_review.md) |
| Mass proofs | [Root](mass/independent_review.md) |
| Complete B08/C14/C15 scope | [Curved_scalar audit](final_criterion_review.md), excluding self-certification of its scalar proof |

The [verification manifest](verification_manifest.json) pins the exact
files by SHA-256 and Git blob hashes. The [work packet](work_packet.md)
records ownership, preserved concurrent scopes and the original input.

## Exact finite verification

Run from the repository root:

```bash
python3 -I -B n1/research/stage45_curved_20261124/kernel/verify_coupling_uniform_normalizer.py
python3 -I -B n1/research/stage45_curved_20261124/scalar/verify_curved_grouped_cuts.py
python3 -I -B n1/research/stage45_curved_20261124/sources/verify_pairing_independent_sources.py --write
python3 -I -B n1/research/stage45_curved_20261124/mass/verify_ward_residual.py
```

The source verifier requires SymPy. All arithmetic checks are exact.
The kernel replay covers every oriented path type and the complete
normalizer series identities through its declared degree. The scalar
replay uses full noncommuting curved SU(2) plaquettes and complete
twelve- and twenty-four-coordinate Gaussian controls. The source
replay retains all 4,096 coefficients of twelve original generators,
all 64 occupation states, all contacts and noncommuting time words.
The mass replay checks six full affine polynomial families, every
source subset, all mass marks, and its explicitly auxiliary controls.
Each certificate states what it actually establishes.

These finite checks establish their algebraic identities. The
analytic uniformity statements rely on the written proofs and their
declared hypotheses. Neither finite replay nor a passing repository
validator establishes the missing interacting construction.

## Next quantitative obligation

Use the same complete curved physical history integral to control
the scalar compensator, rough fields, higher fermion terms, original
microscopic source dictionary and signed normalization together.
Show that its actual output satisfies every existing next-input
inequality. In parallel, bound the complete Ward residual relative
to its nonzero physical determinant and establish endpoint signs on
an admitted critical interval. These remain the route from the
present accepted 40 to the requested 45.
