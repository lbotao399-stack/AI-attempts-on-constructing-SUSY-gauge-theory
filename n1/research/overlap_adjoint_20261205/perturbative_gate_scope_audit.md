# Gate scope of the higher-loop and complete-source remainder packet

Issue #305; route `adjoint_overlap`; 5 December 2026 (Asia/Shanghai).
Human operator: Li Botao. Separately tasked acceptance auditor:
ChatGPT GPT-6 Astra Pro, `/root/vacuum_margin`.
Input main: `8d84ea810ff80fbbaeec1ecebd250e178dbc9832`.
This is an internal AI scope audit, not external human refereeing or
formal verification.

## Frozen inputs and separation of roles

| Read proof | Author | SHA-256 |
|---|---|---|
| [Higher-loop step and collar](three_loop_step_and_collar_remainder.md) | `/root/overlap_audit` | `052dbb1b091e0ec09e11a3ccfde77cd32e2f6ae6795881ccbf7d8443ff3b2a7b` |
| [Finite-order complete-source remainders](finite_order_full_source_remainders.md) | `/root/source_integrability` | `c00203ab8dd38fbe47e888cc600aafc93a18fce16d1221ffb855f4f71bb05337` |
| [Complete-source remainder stability](full_source_remainder_stability.md) | `/root/vacuum_margin` | `7239a3133e4bf36387dced115c3f9732877b2bcf4cc3b248d7b8766126b3339b` |

The auditor did not author the first two proofs. The third proof is the
auditor's contribution; its mathematical review and exact replay were
performed separately by `/root`. This note is not an independent
mathematical review of that self-authored proof. It assesses the packet
against the unchanged [catalog](../../milestones/catalog.md) and
[ledger](../../milestones/ledger.json).

The read [integration checkpoint](perturbative_control_checkpoint.md),
SHA-256 `70884a96a4a84bd71165a5496e07c6e7f7bcf0024877e64bd8658ddbe7e72055`,
agrees with this scope verdict. Its integration input
`87d5cca5fe6f0fd5118dbaffd97bed03236aa23b` preserves the concurrent
merged files without importing additional scientific conclusions.

## What has been supplied

The coupling note distinguishes continuum dimensional-reduction
coefficients from the uncomputed finite matching to this lattice route.
It computes the complete scale-three polynomial and its scheme change.
Under its explicit actual beta-function remainder and domain hypotheses,
the error of the displayed three-loop step is at most

\[
\frac{128K+1}{7b^3},\qquad b\ge2,\qquad b^3\ge128K.
\]

The original collar's quadratic-plus-quartic jet invariant prevents a
scalar coupling retag from silently removing that independent remainder.
The shooting and thermal-anisotropy estimates retain their actual
construction and admissible-domain hypotheses.

The ultraviolet note proves complete-matrix and first-lift disks,
explicit Taylor remainders, and all 63 ordered scalar words through
degree six. It retains both block-path derivatives, the complete Schur
source transformation, the original collar, and saturated coefficients.
These are vertices and controlled local remainders; the subsequent
gauge contractions and physical renormalization are separate calculations.

The source-stability theorem controls quadratic and higher even
remainders and proves a normalized polynomial approximation. Its
unconditional comparison price remains

\[
\frac{\int G_\infty\,d\mu_\beta}{Z_0}
\le2^{650N^4}(1+\beta)^{(9N^3+3)/2}.
\]

Small error of an auxiliary approximation does not give a uniform bound
for the original source functional itself. Fixed-degree local bounds
also do not remove the displayed volume cost.

## Literal acceptance decisions

| Gate | Assessment of every required part | Preserved status; earned credit |
|---|---|---|
| [C14](../../milestones/catalog.md#c14) | Near-zero quartets and topological saturation are retained. The original vacuum-normalized physical-resolution source/composite integral remains unbounded at the required uniformity. Neither the chiral expectation/profile factors nor another complete normalization mechanism has been controlled. | Partial; `0/2` |
| [C15](../../milestones/catalog.md#c15) | The ultraviolet components and source identities do not yet combine the actual small-field region, its complement, massless source control and extraction into a complete physical step. Every actual output interaction, parameter, source radius and next-input constant has not been checked. Algebraic covariance, contacts and axial identities do not supply those missing quantitative conclusions. | Open; `0/2` |
| [C16](../../milestones/catalog.md#c16) | Continuum coefficients and conditional recursion estimates do not solve the actual lattice recursion with a matched fixed-physical-scale condition. The required nonperturbative remainder, admissible trajectory, and relation of every tuned bare parameter to the physical data remain unproved. A chosen logarithmic path does not supply them. | Open; `0/2` |
| [C18](../../milestones/catalog.md#c18) | Local logarithmic estimates and leading pressure do not bound the residual vacuum normalization in the complete scale induction. The fully integrated retained hierarchy has no proved uniform bound, and an exponential volume price is still explicit. | Partial; `0/1` |

These decisions follow from the gates' own unproved clauses. They do not
impose completion of every listed dependency as an additional ordering
rule; [workflow Section 4](../../milestones/workflow.md#4-dependencies-and-research-order)
still permits valid finite-cutoff results at their proved scope.

**Signed verdict:** accept the packet as substantive, bounded suppliers
at the separately reviewed scopes; award no new gate credit. The overlap
score remains `184/5=36.8`; Wilson--Majorana remains `1012/25=40.48`.
The first attainable qualifying overlap score remains `204/5=40.8`.
All criteria, atomic weights and existing route credits are unchanged.
The ledger was not edited; its audited SHA-256 is
`25df95461ca12b990defdffb729ed20bb2b0d3f5439be3cf27ca6b18581eea21`.
