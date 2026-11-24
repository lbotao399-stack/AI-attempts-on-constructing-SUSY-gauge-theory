# Background and normalized-reference work packet

**24 November 2026. Task: Issue 27, `stage40-wilson`.**

- Human operator: Li Botao (`lbotao399-stack`).
- AI system and author: ChatGPT, GPT-6 Astra Pro, background-locality agent.
- Route and milestones: Wilson–Majorana; unchanged C12/C13 interfaces.
- Exact input commit: `3a1ef24ce9aa14136449c3935b159c9be1332f9c`.
- Exact input tree: `286c9e9deab9fda28e2d3d507287665524003d3e`.
- Output scope: `n1/research/stage40_joining_20261124/background/` only.
- Live Issue 27 was read; its assignee remains the authorizing user.

The first missing estimate is the full measure-valued Taylor norm of a
background-varying **normalized** local reference. A real probability
bound does not make derivatives of that measure disappear. The earlier
weighted-product theorem explicitly left this estimate open.

The proposed mechanism uses the original compact link variables and
fixed Haar domains. A local cell reference and its analytic soft weight
are translated by the local staircase. Haar invariance makes their full
normalizer exactly independent of the coarse background. A weighted
complex estimate then bounds every measure coefficient, with the unused
half-good-weight required for the preceding Mayer contraction.

The actual Wilson cross-cell Gaussian is retained in the compensating
interaction. A separate exact two-link calculation tests the conjecture
that this compensator might be weak. Its failure must be preserved;
it cannot be removed by a choice of reference normalization.

## Completed bounded results

1. [Complete normalized compact reference](analytic_normalized_compact_reference.md):
   fixed original Haar domain, exact background-independent normalizer,
   and an explicit positive complete measure-coefficient radius. This
   includes derivatives of the normalized changing law.
2. [Actual cross-cell obstruction](cross_cell_compensator_obstruction.md):
   the complete finite-coupling scalar mixed difference is at least
   \(329/768\), whereas the proposed all-weak criterion forces at most
   \(1/3=256/768\). The exact lattice program checks the complete
   nonforest/path/plaquette geometry supporting this obstruction.
3. [Finite-depth compact whitening](finite_depth_compact_whitening.md):
   an actual global compact diffeomorphism of all nonforest links,
   its true gauge Hessian, its full Haar Jacobian and complete
   supported analytic Jacobian atoms, and a real compact stability
   estimate without an exterior-volume constant. The analytic radius
   and support exponent are explicitly degree-dependent.
4. [Independent two-link review](two_link_compact_change_independent_review.md):
   the coordinating agent's compact radial/shear control and complex
   Cayley obstruction, with an independent exact verifier replay.

The symmetric compact map was developed after the cross-cell
obstruction. It resums the strong tangent through an exact group
change; it does not alter the failed all-weak test or remove that
obstruction from the record.

The two independent reviewers of the new whitening theorem are the
GPT-6 Astra Pro scope-review and operator-extraction agents. Their
separately attributed reports belong to their own packet scopes.
The theorem is not accepted by its author's review alone.

## Commands actually run

    python3 -I -B n1/research/stage40_joining_20261124/background/verify_cross_cell_compensator.py
    python3 -I -B n1/research/stage40_joining_20261124/background/verify_finite_depth_compact_whitening.py
    python3 -I -B n1/research/stage40_joining_20261124/compact/verify_compact_whitening.py

All three completed successfully. The last was an independent replay
of the coordinating agent's program. The finite-depth certificate
checks 36 exact polynomial cases, 1,872 coefficients, and the
noncommuting symmetric second-order identity. These are finite
checks; the all-volume statements are supplied by the written proofs.

The remaining application is the full transformed nonlinear
boson/fermion/source joining estimate in one common pinned norm,
with its physical retained normalization and later-depth family.
No C12/C13 completion or score change is assumed.
