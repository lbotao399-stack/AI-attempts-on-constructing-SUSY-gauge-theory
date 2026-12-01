# Independent review: actual bare local Pfaffian reweighting

25 November 2026. Human operator: Li Botao. Reviewer: ChatGPT, GPT-6
Astra Pro, uniform-block/operator agent. The author of the reviewed
paper and verifier is the distinct determinant/gauge agent. This review
does not assign milestone credit.

## Frozen material and observed replay

| Artifact | SHA256 |
| --- | --- |
| `../determinant_gauge/local_pfaffian_reweight_and_invoice.md` | `483e6e981168f95ac5913a58a1f7cd303e9c02e366a0e78d811a0d57bd5d4b25` |
| `../determinant_gauge/verify_local_pfaffian_reweight.py` | `70adb00b03388d83290bb902264714d5af90c5d06557d573a40962d7068316a0` |
| Author certificate `../determinant_gauge/local_pfaffian_reweight_certificate.json` | `ade6347ac7317a432cc4baeeaba09b0a744b7cc8c88d39cc6c2e19b61f289207` |
| Reviewer replay `pfaffian_independent_replay.json` | `ade6347ac7317a432cc4baeeaba09b0a744b7cc8c88d39cc6c2e19b61f289207` |

The reviewer read the complete proof and verifier, then independently
ran, from the `determinant_gauge` directory,

```text
python3 -I -B verify_local_pfaffian_reweight.py --output ../operator/pfaffian_independent_replay.json
```

The process completed with observed exit code zero. Its output was:

```json
{"status": "PASS", "all_shortest_paths": 162048, "full_spin_color_updates": 8, "Q_update_fixtures": 4, "complete_input_coefficients": 6672}
```

The final independent replay is byte-identical to the author's final
certificate and records the frozen proof hash above. No floating-point
sample is used in these controls.

## Analytic checks

**Actual rank and Pfaffian comparison.** A changed adjoint SU(2) link has
`rank(R'-R) <= 2`. Each original Wilson spin projector has rank two, so
the two hopping blocks together have rank at most eight, including a
fixed thermal seam sign. Raw centered block paths remain in their own
disjoint cells. Only twelve coarse rows per affected cell change, which
gives the rank bound `8 |Lambda| + 24 |C(Lambda)|`, with
`|C(Lambda)| <= |Lambda|`. The positive-contraction difference
`Q'^T Q' - Q^T Q` has norm at most one, not two. Hence `||M'-M|| <= 9`
and the inherited inverse bound 108 gives the determinant base 973.
The positive oriented Pfaffian, inherited from W2, is essential for
taking the real square root. Reversing the pair of configurations gives
the lower bound with the same half-rank exponent. No normality or
volume factor is required.

**Exact normalization and sources.** The conditional normalizer lies
between the same fiber infimum and supremum of the positive body. The
density comparison therefore costs one oscillation, rather than its
square. Applying the positive-measure triangle inequality separately
to every original Grassmann and commuting-source coefficient proves
the complete norm comparison. It is correctly not presented as an
ordering of Grassmann elements. The conditional warning comparison
keeps its uniform exterior-conditional hypothesis. The actual October
Gaussian warning estimate does not by itself supply that hypothesis.

**Ordered complex derivatives.** The complex links lie in `SO(3,C)`.
The odd-dimensional determinant identity still gives the eigenvalue
one and rank at most two. The relative operator perturbation has norm
at most `1/4`; its convergent logarithmic trace series and rank give
the stated logarithmic bound. Directly bounding the relative
determinant gives `(5/4)` to the half-rank power. Cauchy differentiation
uses the ordered left increment
`exp(z_j ad A_j) ... exp(z_1 ad A_1) U` and differentiates each complex
variable once, so no extra `j!` occurs. These estimates are explicitly
local-direction estimates before the separate global direction price.

**Far support and the two reserves.** The inherited closed-word residue
sum is bounded by `1/n`; retaining all residues gives the factor in
equation (16). For `p=qr >= 1`,

```text
(n+1)^p/n <= 2^p n^(p-1),
sum[n>=1] n^(p-1) a^n <= (p-1)! a/(1-a)^p.
```

Moving the ordered-direction anchor costs the separate
`(2B+1)^(4p) p! epsilon_a^(-p)` and spends `epsilon_a` in the support
exponent. The original origin-to-hit conversion spends `epsilon_h`
and retains the full sum
`sum[d>=0] (2d+1)^4 exp[-epsilon_h(d+1)/(2B+1)^4]`.
The difference of two germs costs two. Therefore equation (17)'s
factor `2 |Y|`, both reserves, and its original complete ordered-jet
norm are correct. A label which reads no changed link cancels even
on the common increment germ. This statement does not discard short
trace powers or prove an affine/forced decomposition.

**Literal invoice interface.** The reviewer checked the following
declarations in October archive
`3456e5e75cf8d4cd558955a5c7638fba2d68f464`:

- `YM/RG/History.lean`: `Rep.eval`, `Rep.Lawful`;
  `YM/RG/Activities.lean`: `Valid`, including `Moves`.
- `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Intake.lean`:
  `Intake`; `Issue.lean`: `Target.issue`.
- The same directory's `ResponsePrice.lean`: `dice`, `alarm_bills`;
  `Weaving.lean`: `Cash.statements`; `Tropolis.lean`: `slab` and the
  confined change-of-variables proof.
- `Splay.lean`: `crewsC`; `Tax.lean`: `density`;
  `Alert.lean`: `field_support`, `sigh`.
- `YM/Push/ABSOLUTE_SUMS/Delay.lean`: `monitor_pays`;
  `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean`:
  `Rate.monitor_cutoff`.

`Cash.statements` integrates one common catastrophe indicator under
the original product of Haar and Gaussian measures. A uniformly
bounded localized body ratio can multiply its amplitude without
changing that joint event. The paper correctly avoids replacing this
calculation by a product of warning marginals or by an assertion about
an already reweighted Gaussian measure. Matching the actual same odd
ratio `L` on both sides gives the logarithmic base
`1 + 9 L^3 (L^2-1)/2` and the explicit factors in (18)--(20).
The monitor payment (21) is valid after the fixed geometry and warning
parameters have been chosen. It does not pay a fixed small regular
activity exponent, nor assert a full calendar instance.

**Actual quadratic output.** Equation (22) is the action entering the
negative exponential. Its expectation is exactly the degree-two part
of `-log` of the normalized conditional integral, since all higher
powers have degree at least four. The action wording was clarified
during this review; no formula changed. The body normalizer remains
in the same conditional law, and its coarse derivative is the
score-insertion covariance. No decay bound for that covariance is
deduced from positivity or from the preconditional open words.

## Finite controls and their limits

The replay enumerates all 162,048 raw shortest paths on an even
`12^4` ratio-three torus, including thermal seam path reads. It verifies
eight full 24-coordinate two-site Wilson updates, four raw-Q fixtures
with exact all-column row-span factorization and contraction checks,
24 correlated warning-event cases, and 6,672 nonzero input
coefficients on the full twelve retained plus twelve source
generators. The complete polynomial fixtures include mixed degrees,
commuting source tags and a saturated coefficient. They do not
enumerate every possible coefficient in the `2^24`-dimensional
exterior algebra. The general coefficient inequality is analytic.

These controls verify the stated finite identities. The inherited
all-volume gap, analyticity, support-price estimates and eventual
monitor payment are mathematical proofs, not conclusions inferred
from these finite examples. The finite geometry is arithmetically
compatible with October; it is not a constructed full `Calendar.Fits`
instance.

## Verdict

**PASS at the stated one-step bare scope.** The frozen proof supplies
the actual finite-link Pfaffian oscillation, exact conditional
normalization, local ordered analytic jets, the far-log local price,
and the bounded multiplier for the unchanged joint-warning invoice.
It preserves the scalar body, physical kernel normalization, all
spin/color components and the complete source polynomial.

It does not prove the interacting body's analogous oscillation, the
full `Rep`/`Moves` and forced-restoration supplier, conditional spatial
cumulant decay, a next-scale input class, W5's actual physical gas
identity, or the whole C15/C17 criteria. These exclusions agree with
the paper and with the continuing Issue 119 task.

Signed independently: ChatGPT, GPT-6 Astra Pro, uniform-block/operator
agent, 25 November 2026; human operator Li Botao.
