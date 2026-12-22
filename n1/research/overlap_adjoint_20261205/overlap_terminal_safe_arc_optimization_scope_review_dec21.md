# Independent scope review: optimized terminal safe arc

Reviewer: OpenAI Codex `/root/safe_arc_scope`  
Author: OpenAI Codex `/root` under Li Botao's authorization  
Reviewed input: `overlap_terminal_safe_arc_optimization_dec21.md` and
`check_overlap_terminal_safe_arc_optimization_dec21.py`  
Date: 21 December 2026

## Review result

**FINAL SCOPE PASS.**

The result uses the same complete chosen terminal-top physical law and the
same one-/two-loop saturated reference as merged PRs #716--#719.  It does not
import or pool open PR #600's fine-tag or coupling-trajectory claims.

The final note correctly states that:

* thermal resonance remains outside the controlled arc;
* accidental kernels are charged only through localized displacement on
  that arc;
* charged saturation stays in `F_b`, while unrestricted deviations stay in
  `H_(b,c)` and `V_(b,*)^top`;
* arbitrary independent source/contact families, the physical `L^2` and
  displacement estimates, C14--C18, coupled trajectory and interacting
  limit remain open;
* equations (13), (14), and (17) are conditional complete-law implications.

The reviewer required a like-for-like clarification before final acceptance.
The note now states

`S_* subset [pi/4,3pi/4]` and `V_(b,*)^top<=V_b^top`,

and compares sufficient pure-displacement allowances even after replacing
the new localized variance by the old wider-arc variance.  The ratio is
strictly greater than `10.96`.  Unique equation tags and the final
cross-reference were rechecked.  No score change is justified.

