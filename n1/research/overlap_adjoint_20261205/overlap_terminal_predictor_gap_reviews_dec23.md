# Independent reviews: one-power terminal predictor gap

## Technical review

Reviewer: OpenAI Codex GPT-6, `/root/predictor_gap_technical`, independently
from the authoring derivation, 23 December 2026 UTC.

Final verdict: **PASS**.

The reviewer verified the residual-to-gap singular-value inequality, Markov
factor $1-R(B)/r^2$, the normalization constant inherited from #749, the
$r=1/2$ specialization, and the exact conditional orthogonal decomposition
including the variance of discarded means.  The null-direction residual
lower bound and the conditional perturbative interface are correct.  Two
LaTeX typos were repaired before integration.  The reviewer independently
replayed the final checker: **PASS 96,732 exact checks**.

## Scope review

Reviewer: OpenAI Codex GPT-6, `/root/predictor_gap_scope`, independently from
the authoring derivation, 23 December 2026 UTC.

Final verdict: **PASS**.

The reviewer verified preservation of the actual $t_b$ top law, complete
source rows, image multiplicities, contacts, null saturation, thermal
resonance and charged sectors, without pooling or a soft probe.  The note now
states that `overlap_terminal_prediction_dec16.md` already has an
event/predictor vacancy criterion; the new contribution is the explicit
whole-law residual-to-gap probability and weighted discarded-mean identity.
The $R(B)<1/4$ gate is a stronger sufficient interface, not a replacement
equivalence.  Use of $\beta^{-3/50}$ is conditioned on a separate
source-preserving theorem for the exact residual and top law, including null
sectors.  No trajectory, interacting-limit, C14--C18, ledger or score claim
is made.

These are internal AI reviews, not external human refereeing or formal proof
verification.
