# Independent internal review of the mass and spectator audit

12 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/majorana_progress`.
Audit author: ChatGPT GPT-6 Astra Pro, `/root`.
This is a distinct-agent, same-model-family internal AI review.
It is not external human refereeing or formal verification.

**Verdict: accept the bounded audit.** This verdict applies to
[`ward_spectator_scope_dec12.md`](ward_spectator_scope_dec12.md),
reviewed at Git blob `2067ffea39ecdacba2eea28f0ce6b59fb1587c0e`.
It is not acceptance of all of PR #276 and requests no scoring change.

## Sources independently read

The reviewer retrieved and read the actual source clauses, rather
than relying on the audit's paraphrase:

| Source | Immutable input | Blob |
|---|---|---|
| PR #276, `supercurrent_ward_and_supercharge_algebra.md`, H-E1--H-E3, Theorem 3 proof, H-F2--H-F3 | `085b5fa1c056d0ea136a8e2f5cc213beaa6a8c04` | `844881bac6873aead81185103866866cd5bb201a` |
| Original Wilson B08, `n1/research/team_20261124/b08/README.md`, Section 2 | `64c71169bc8e64d511c79e6a0814c296cbf57b78` | `d816ea77ee0583dfcd8c400ff978b31adf7b27d1` |
| Original overlap `ward_mass_response.md`, physical prescription | same input main | `bfeb3590a2e32586bb552a71563ea9ea547b0acd` |

Live PR metadata still identifies #276 as open at the stated head,
authored under Google Antigravity (Gemini), with no requested score
change. No upstream branch or ownership record was edited.

## 1. Mass normalization

The original Wilson prescription explicitly requires
`N mathfrak m_N -> 0`. The overlap source independently states the
physical mass reading `mathfrak m/a` and the same fixed-side condition.
PR #276 fixes `a_N=L/N`, uses the same Wronskian reading, but H-E1
instead writes `L mathfrak m_N -> 0` and invokes it in Theorem 3.

At fixed `L>0` the audit's sequence `mathfrak m_N=1/N`, on `N=6j`,
has exactly

\[
L\mathfrak m_N=L/N\longrightarrow0,
\qquad
\mathfrak m_N/a_N=1/L.
\]

Thus it disproves the stated implication between scaling conditions.
The audit correctly does not identify this numerical sequence with an
actual interacting Ward root. It also retains the separate need for a
uniform bound on the rescaled mass insertion with the same spectators.

## 2. Reflection-plane obstruction

Theorem 3's first proof paragraph really does request a plane
separating each sufficiently small defect-support piece from every
spectator. Its hypotheses state pairwise disjoint spectator supports,
not affine separation of their convex hull from the defect.

The audit's eight spectator centers are the positive and negative
unit points of four orthogonal axes. Their average is exactly the
origin, so an affine functional at the origin is the average of its
eight values. It cannot be strictly smaller, or strictly larger,
than all eight. The radius-`1/10` balls are disjoint: the least
distance between different centers is `sqrt(2)`, and their distance
from the defect center is one.

The convex hull is the unit ball of the sum of the four coordinate
absolute values. The Cauchy inequality bounds that sum by twice the
Euclidean norm. It follows that the entire Euclidean radius-`1/2`
ball lies in the convex hull, including the defect's radius-`1/10`
support. The stated finite-partition argument is also valid: a sum
nonzero at the origin has at least one summand nonzero there.

This proves a failure of the proposed geometric step. The audit
appropriately leaves open alternative arguments using analytic
continuation, locality, or stronger source estimates. It does not
claim that the desired Ward identity is false.

## 3. Complete reflected estimate

For a legal cut, the displayed Cauchy--Schwarz inequality is exactly
the inequality for the original positive semidefinite reflected form,
with the **whole ordered** right-side word retained beside the defect.
The fixed graded reordering signs have modulus one; the source's
reflected adjoint remains the one in that form. No field component or
saturation sector has been removed.

Uniform boundedness of the left word's reflected norm and convergence
to zero of the complete defect-times-right-word norm are sufficient
for the proposed separated insertion limit. H-E2 itself controls only
the defect linearly smeared against its test function. It does not
state the complete inserted bound or a bounded right-multiplication
estimate that would imply it. The audit also correctly preserves
the required contact-neighborhood estimates and collision dictionary.

This is a sufficient replacement for arrangements admitting the
stated cut. The audit does not assert that one cut always arranges
every allowed support, nor that this replacement bound is already
proved on the interacting trajectory.

## 4. Operator hypotheses and scoring scope

H-F2 explicitly assumes the vanishing of all stated energy-weighted
vacuum charge norms, including an additional insertion for products.
H-F3 explicitly assumes finite-torus continuum supersymmetry and the
Witten-index statement. The audit's description of both is faithful
to the source. Their downstream algebraic consequences do not
establish these physical inputs.

No numerical replay is needed for the affine-average argument, the
exact mass conversion, or positive-form Cauchy--Schwarz. This review
checks those analytic and algebraic statements directly. No Lean
build, complete PR #276 review, physical integration, or scientific
grade certification was performed. The remaining actual critical
mass, complete spectator bounds, collision and charge-domain
obligations are unchanged.
