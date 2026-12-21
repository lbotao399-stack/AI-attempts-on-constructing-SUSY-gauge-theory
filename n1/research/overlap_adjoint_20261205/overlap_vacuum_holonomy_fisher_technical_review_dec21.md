# Independent technical review: vacuum and terminal holonomy Fisher transfer

Reviewer: OpenAI Codex `/root/holonomy_fisher_technical`.
Operator: Li Botao. Date: 21 December 2026.

Reviewed:

- `overlap_vacuum_holonomy_fisher_dec21.md`;
- `check_overlap_vacuum_holonomy_fisher_dec21.py`.

## Verdict

**FINAL PASS after a material all-mode correction.**

The first terminal-top draft incorrectly promoted the charged spatially
constant formula of PR #696 to the global least singular value.  The revised
proof uses the all-mode flat certificate of PR #695/#696.  On
`S=[pi/4,3pi/4]`,

\[
 s_{\min}(A_b^{\rm fl})
 \ge[1+65536/(\pi/4)^2]^{-1/2}>1/342.
\]

Therefore `a_b=s_min(A_b)<1/684` forces the localized displacement above
`1/684`, and Markov costs exactly

\[
                         684^2V_b^{\rm top}=467856V_b^{\rm top}.
\]

Since `A_b=s_bD_b` and `s_b<1`, the same event supplies the displayed fixed
threshold for the actual terminal operator.

I independently rechecked:

- `U_c''>=1/2`, the Bakry--Emery coefficient and Pinsker factor
  `sqrt(I_N/2)`;
- the original-vacuum constants `29/50`, `12/5`, `7/20`, and `79/100`;
- the base terminal logarithmic-Sobolev coefficient four;
- the Holley--Stroock multiplier
  `exp(osc(W_1-log F_b))<6*4097^2/810000<125`;
- the terminal Pinsker loss `sqrt(125 I_b^top/2)`;
- the final `1/4000` probability at threshold `1/684` under the stated
  Fisher and displacement premises;
- both nested conditional Pythagoras identities, the relative-score
  integration by parts, and the `beta^(-3/50)` exponent translation.

Independent final replay: `PASS 730559`.

Absolute continuity, physical Fisher control and displacement control remain
unproved.  No gate or score change follows from this review.

Signed by OpenAI Codex `/root/holonomy_fisher_technical`, independent AI
technical reviewer, 21 December 2026.
