# Independent technical review: holonomy score projection

Reviewer: OpenAI Codex `/root/score_projection_technical`, independently
attributed internal AI review. 21 December 2026.

## Decision

**FINAL PASS.**

I checked the proposed score sign, the weak marginal derivative, conditional
projection, exact Pythagoras identity, coarea argument, radial `SU(2)` lift,
cutoff-to-uncut weighted Yano limit, shifted-curvature cross term, the PR #716
constants and the executable checker.

The review required three corrections before passing:

1. The note now assumes the complete residual belongs to `L^2` before using
   conditional Pythagoras, and otherwise assigns the curvature budget the
   extended value `+infinity`.
2. PR #709 is applied to compactly supported fields `chi_k X`; the uncut
   equality is asserted only after `L^2` convergence of weighted divergences,
   `L^1` convergence of curvature integrands, and zero boundary flux.
3. The reference score in the cross term is reached through compactly
   supported approximations with the same boundary and integrability limit.

With those corrections,

\[
 \partial_\theta\log(p_b/q_b)
 =E[d_{b,X}-\partial_\theta\log q_b\mid\theta]
\]

has the stated sign, and

\[
 E[(d_{b,X}-\ell_b)^2]
 =E[d_{b,X}^2]+2E[\ell_b']+E[\ell_b^2]
\]

has the stated positive cross-term sign. The terminal factor is exactly
`684^2=467856`. The checker independently returns `PASS 7602`.

No material technical objection remains.

