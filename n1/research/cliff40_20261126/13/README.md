# Cliff40-13: the coupled physical Ward response

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent `physical_mass`.
Task [147](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/147),
under Issues 134 and 120. Route: Wilson–Majorana. Frozen criterion: B08.
Input main: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
Output scope: `n1/research/cliff40_20261126/13/` only.

## Result

The original physical Ward mass has an exact response to simultaneous
changes of the gauge coupling and the bare mass. Holding the *output*
gauge coupling fixed adds a mixed gauge-response term. The coefficient
of the cubic Wilson defect also differentiates: its coefficient is
`1/beta`, and its derivative is `-1/beta^2`.

[The proof](coupled_physical_response.md) derives those terms in the
complete original compact integral, including all source contacts. It
then gives the exact Jacobian converting this response to the output
mass coordinate and a conditional quantitative matching criterion.
The inherited quaternionic spin identities also prove that all six
original Ward contractions and their defined quotient are real.
The proof makes a full oriented Berezin change of variables and
includes singular backgrounds; original-model reality is established
without an additional assumption.
The existing proof of a slope at fixed *bare* coupling is insufficient
for this coupled question; an exact negative control exhibits a slope
reversal and no zero on the prescribed fixed-output-coupling interval.

This does **not** prove nonvanishing of the physical two-contraction
determinant or existence on the interacting trajectory. The PR109
obstruction remains effective. No source, acceptance statement,
coordinate normalization, or scientific score is changed. Issue 147
remains open pending the relative mixed-response and matching bounds.

## New versus inherited

| Input/result | Status |
|---|---|
| Original clover Ward condition, scalar quotient, full mass mark | Inherited from PR75 and stage45/stage41 proofs |
| Reality of all six original contractions and their quotient | Proved corollary here of N15's exact inherited spin identities; full original Berezin integral |
| Full coupling mark, explicit cubic-defect derivative, and mixed source derivatives | Proved here |
| Exact response on `beta_0 = constant` and Jacobian ratio for the `mu_0` coordinate | Proved here, conditional only on the stated coordinate domain |
| Complete-source comparison to `mu_0`, including kinetic-current mixing and original physical scaling | Algebraic identity and quantitative conditional theorem |
| Relative mixed Ward bound and zero on the actual interacting trajectory | Open |

The first missing estimate is the relative bound (18) of the proof,
together with the full original-source matching bounds (22). Neither
follows from an unmarked action norm, transfer positivity, or a positive
contact matrix.

## Reproduce

```sh
python3 -I -B n1/research/cliff40_20261126/13/verify_coupled_response.py --check
```

The exact verifier checks all sixteen Clifford products in the
inherited spin frame, all three original complete three-color source
rows, both original spin-trace contractions, and two sign-sensitive
controls. It also checks the parameter algebra, the explicit
coupling contact, and every coefficient of a twelve-generator
compact SU(2) auxiliary source integral through two gauge and two mass
marks. The auxiliary integral is identified as such: it is not an
evaluation of the four-dimensional interacting Wilson integral.

Separate internal AI review:
[independent_curvature_agent_review.md](independent_curvature_agent_review.md),
by the separately tasked determinant_curvature agent. The reviewer
replayed the verifier and requested justification of the original
quotient's reality. Subsection 1.1 now supplies its full proof from
the pinned N15 identities. The review records its exact reviewed hashes.

Lean status: no Lean declarations, imports, substitutions, axioms, or
build are supplied or claimed. This packet is an analytic proof and
an exact finite calculation with separately attributed internal AI
scope review. It is not formal kernel verification or external refereeing.
