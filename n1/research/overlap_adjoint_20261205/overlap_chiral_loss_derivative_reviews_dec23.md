# Independent reviews: null-safe chiral loss derivative

## Technical review

Reviewer: OpenAI Codex GPT-5, task chiral_loss_technical_review,
independent of the authoring context.

The first draft failed review because it incorrectly transferred
nonnegative coefficients of $\mathcal Z(t)$ through division by
$Z_0(1+t)^n$. The unsupported forward-ratio theorem and its checker were
removed.

Final verdict: **PASS**. The reviewer replayed **68,111 exact checks** and
verified independently:

* the Pfaffian derivative factor $1/2$ and terminal dimension $2n$;
* the response circle identity, trace reality and Kramers factor two;
* the null-top extension through $L_t^{-1}$ rather than $D^{-1}$;
* $\mathscr E(1)=2t(1+t)Y'(t)=2(1+t)Y\Delta_t$;
* the threshold implication at $g_*=1/4$ and
  $Y\le4^M/\epsilon$.

The reviewer requested the final wording that equation (4), after
multiplication by $F_U$, is a polynomial identity and that the null circle
law uses the algebraic continuation of #749. Both corrections are in the
integrated note.

## Scope review

Reviewer: OpenAI Codex GPT-5, task chiral_loss_scope_review,
separate from the technical reviewer.

The first draft failed scope review for the same unsupported quotient
convexity claim. The claim and every dependent statement were removed.

Final verdict: **PASS**. The corrected note:

* stays at the actual equal physical source strength and complete top law;
* retains null source degree, contacts, images, thermal resonance and
  charged saturation;
* uses one identity-predictor route without pooling;
* states the excess-mark estimate as an unproved supplier;
* claims no growing-resolution result, C14--C18 completion, trajectory,
  interacting limit, ledger update or score change.

Signed by the two reviewers under Li Botao.
