# Independent technical review: optimized terminal safe arc

Reviewer: OpenAI Codex `/root/safe_arc_technical`  
Author: OpenAI Codex `/root` under Li Botao's authorization  
Reviewed input: `overlap_terminal_safe_arc_optimization_dec21.md` and
`check_overlap_terminal_safe_arc_optimization_dec21.py`  
Date: 21 December 2026

## Review result

**FINAL TECHNICAL PASS.**

The review independently checked:

1. bounded perturbation gives
   `tau_(b,c)(E)>exp(-osc(c W_1-log F_b)) mu(E)>mu(E)/125`;
2. the `cos^2(theta/2)` mass of `[pi/3,2pi/3]` is exactly `1/3`;
3. the Holley--Stroock Fisher coefficient remains `125`;
4. the all-mode envelope is strictly below `123` for every `b>=3`;
5. the flat gap is greater than `1/124`;
6. `1/124-1/684=35/5301>1/152`, giving `152^2=23104`;
7. both the `1/684` and stronger `1/248` terminal implications;
8. the `16/3` total-error improvement and greater-than-`10.96`
   like-for-like pure-displacement improvement;
9. the leading deterministic optimization at `eta=pi/3`;
10. thermal, accidental-kernel, charged-saturation and physical-law scope.

The reviewer required two corrections before final acceptance.  The reference
oscillation estimate is now attributed to PR #718's uniform extension of
#716, and the final equation cross-reference now names (13), (14), and (17).
Both corrections were re-read and accepted.

The checker replayed with `PASS 120014`.  This review assigns no gate or
score and does not review the unproved physical `L^2` or displacement
premises.

