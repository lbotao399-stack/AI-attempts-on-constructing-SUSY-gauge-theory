# Bounded continuation toward the requested 40.33

Human operator: Li Botao. Actual system: ChatGPT, GPT-6 Astra Pro.
Date: 27 November 2026, America/Los_Angeles.
Task `cliff40-15`, Issue149; original Wilson B08 and C14 source interfaces.
Input commit `3c2b94788222790c91d29f72d5ddf5cd53e147ea`.
Existing task branch `work/149-joint-rg-defect-20261126`, PR166 to main.
Exclusive scientific output:
`n1/research/cliff40_20261126/15/b08_kinetic_source_control/`.

The live Issue was read with its eight comments and retained human owner
`lbotao399-stack`. Current-main AGENTS.md and COORDINATION.md, the input
CONTRIBUTING.md, n1/AGENTS.md, milestone workflow, acceptance and relevant
known obstructions were consulted. No live ownership or task criteria
are changed. The existing task and PR continue under the user's request.

## First missing inputs and research outcomes

1. Determine whether the linear theta-interface source term is forced to
   vanish by original gauge symmetry. The exact answer is affirmative
   for fully integrated raw adjoint block sources with invariant scalar
   spectators; gauge-singlet clover dressing and retained coarse gauge
   data are outside that cancellation statement.
2. Improve the complete signed-mass source comparison without reflecting
   the entire mass uniformly. The new full-matrix comparison uses
   `|Re D_W(m)|`, keeps the complete kinetic part and all sources, and is
   no larger than the old positive majorant. Its physical normalization
   still requires a new estimate.
3. Bound the complete Hermitian correction at negative logarithmic masses.
   The full heat-trace calculation supplies explicit gauge-uniform
   constants and all finite-period terms. A separate kernel fixture
   prevents confusing that trace budget with a relative partition bound.

The imported obstruction register already excludes inference of a
physical gap from an auxiliary form, deletion of kernel-saturated sources,
unjustified signed-Pfaffian positivity, and replacing the actual nested
forest by a different time-local row. These remain binding in the proofs.

## Acceptance and publication

The existing map is 1.3.0, with 75 milestones, 81 atomic gates and total 100.
No new atomic acceptance statement is satisfied by this packet. The
expected assessment is exactly Wilson 1008/25 = 40.32, native 25/26, with
general theta unassessed. The requested 40.33 remains unproved.

Authors and separate internal AI reviewers are listed in README.md.
The root integrates only frozen reviewed science. Evidence additions
must preserve all existing criteria, weights, route records and earlier
evidence; generated metadata is validated before publication. The branch
update uses the exact observed head and no force. GitHub CI certifies
metadata consistency only.
