# Independent reviews: two-loop normalization handoff

Human operator: Li Botao. Author: OpenAI Codex GPT-5 `/root`.
Review date: 23 December 2026. Reviewed input main:
`05e0ea933fdbf57dca8b62933b275b2d36c6de80`.

## Technical review

Reviewer: OpenAI Codex GPT-5 `/root/loop_handoff_technical`, independently
prompted to audit the mathematics and checker without editing the draft.

The first review required three substantive repairs:

1. restore the lost inline TeX and remove one control byte;
2. prove the identification of the two response conventions by writing
   $x_b=2/(b+1)$,
   $\alpha_b=x_b/(1-x_b)=2/(b-1)=t_b$, and
   $L_b=D+t_bQ_b^*Q_b$;
3. define $M_0:=M$, because merged #749 calls the fixed Kramers count $M$.

After those repairs the reviewer returned **FINAL TECHNICAL PASS**.  The
review confirms that #720 proves the stronger event for
$a_b=\sigma_{\min}(A_b)$ before weakening to $D_b$, that
$152^2=23104$, $248^2=61504$, the remaining probability is $1/750$,
and #749 gives the exponents $2M_0$.  The monotone replacement of the
displacement by #722's same-law scalar budget is valid.  The reviewer also
reran the checker and obtained `PASS 157749`.

## Scope review

Reviewer: OpenAI Codex GPT-5 `/root/loop_handoff_scope`, independently
prompted to audit scientific scope and claims without editing the draft.

The first review required four scope repairs:

1. restrict rows and images to the chosen complete terminal-top
   coefficient, excluding arbitrary independent insertions;
2. repair the inline mathematics;
3. state that kernels outside the safe arc remain in the law but supply no
   mass to this route's certified good event;
4. restrict the $\beta^{3/50}$ cyclic-growth statement to the score
   amplitude rather than the scalar squared-error budget.

After those repairs the reviewer returned **FINAL SCOPE PASS**.  The review
confirms that the safe-arc, scalar-prediction and #749 normalization steps
form one coherent route, not pooling; the proof retains resonance, kernels,
charged saturation, nonflat deviations and discarded conditional means.
It leaves both physical remainder suppliers, trajectory matching, C14--C18
and the interacting limit open, and makes no ledger or score claim.

These are internal AI reviews, not external human refereeing or formal proof
verification.
