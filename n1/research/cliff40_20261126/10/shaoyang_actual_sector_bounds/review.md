# Independent AI scope review

Reviewer: OpenAI ChatGPT (Codex), separate agent `/root/scope_review`.
Operator: Shaoyang Guo. Date: 2026-11-30 UTC.
Inspected base: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
This review is AI review, not external human refereeing or Lean verification.
The coordinating author recorded the review returned by the separate agent.

## Decision

Approved for draft-only publication as a bounded partial endpoint result.
No remaining substantive mathematical error found within the expressly
stated positive-body, first-step, quadratic-source domain. The proof
transfers the inherited all-compact inverse estimate to actual normalized
posterior cumulants through four arguments, with volume-independent
source-endpoint summability. Complete-support and score-sum volume losses
remain explicit.

The main objective remains incomplete: joint source/score spatial
summability, physical forced-copy bounds, later interacting inputs and
W5 closure are not established. This is not full #144 acceptance.

## Corrections found and resolved

1. A masked constant has response C D nu(E); source-zero does not mean
   configuration-independent. The note now retains those terms.
2. Supports include every event read, and Y is explicitly a subset of
   the full coarse lattice. A global event cannot be assigned local support.
3. The complete-support quadratic jet needs all root cells. Endpoint
   equation (8) now explicitly includes |Lambda|.
4. Gaussian auxiliary warnings require an exact enlarged law. Derivative
   formulas additionally require the auxiliary conditional distribution to
   be V-independent or include all its extra scores.
5. Full 12/972 source-coordinate counts, physical 3/sqrt(3) dilation and
   independent endpoint versus support exponents are explicit.

## Independent checks

The reviewer independently enumerated set partitions through four arguments:

    (r, partitions, C_r, D_r)
    (1,1,1,1), (2,2,2,3), (3,5,6,13), (4,15,26,75).

The reviewer independently executed:

    python3 -I -B n1/research/cliff40_20261126/10/shaoyang_actual_sector_bounds/verify.py

Exit 0: reproduced 124 cumulant/sector cases, 324 denominator/tilt controls,
ordered-contact coefficients, negative controls and endpoint certificates.
These are finite algebraic controls, not physical gauge integration.
The all-compact inherited analytic proof was read; its applicability is
restricted to the stated first-step operator and mass window.

## Reviewed content hashes

Corrected bytes were re-read by the reviewer. The final endpoint note adds
the reviewer's explicit conservative clarification that numerical P_m remains
unchanged only for V-independent auxiliary conditionals; otherwise extra
scores/contacts must be included and separately priced. The following hashes
identify the reviewed version before that wording clarification:

- README.md: `9f01d4e62ccf246fd7b00296668805add39569b99deace6cdc7e4c11edcee380`
- source_endpoint_bound.md: `a7c9f28c728d9d199bdb6c31c8198035b9f46afc2d1cecbebd98f35ace5fce58`
- verify.py: `9686717d1ca98389aeb6f71af78901041a526e58262504a04db69cf8959de632`

No formal declarations, placeholder proofs or Lean build are supplied.
