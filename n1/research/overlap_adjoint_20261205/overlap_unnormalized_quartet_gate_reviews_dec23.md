# Independent reviews: unnormalized quartet gate

Human operator: Li Botao. Author: OpenAI Codex GPT-5 `/root`.
Review date: 23 December 2026. Reviewed input main:
`6e09d536e5526a5fba21c27f188c3c984d87077d`.

## Technical review

Reviewer: OpenAI Codex GPT-5 `/root/vacuum_loss_technical`, independently
prompted to audit the mathematics and checker without editing the draft.

The first review required two corrections:

1. use the strict bad event $g_*<\delta$ and good event
   $g_*\ge\delta$, aligning the threshold boundary with the checker;
2. restrict the canonical ridge specialization to
   $0<\lambda\le1/4$, matching merged #754, and update the exact replay.

After correction the reviewer returned **FINAL TECHNICAL PASS**.  The review
verified the exact case split

$$
 Y\le\mathscr E(B)
 \quad\hbox{or}\quad
 1\ge\delta^M\bigl(Y-\mathscr E(B)\bigr),
$$

and hence $Y\le\mathscr E(B)+(4L^2)^M$.  It also verified #749's Kramers
exponent, normalization by the original $Q(t)$, the ridge specialization,
and the unnormalized conditional Pythagoras identity.  The reviewer reran
the checker and obtained `PASS 1124921`.

## Scope review

Reviewer: OpenAI Codex GPT-5 `/root/vacuum_loss_scope`, independently
prompted to audit scientific scope without editing the draft.

The reviewer returned **FINAL SCOPE PASS**, then reconfirmed that pass after
the technical corrections.  The review found one coherent route from
#749's product identity through #757's quartet loss to the additive
vacuum-unit bound.  The chosen complete terminal coefficient, its rows,
contacts and image multiplicities, thermal resonance, charged saturation
and exact or accidental kernels all remain in the same physical law.
No soft probe or vacuum-positive replacement is introduced.

The review also confirmed that the $\beta^{-3/50}$ statement is conditional
on a same-law unnormalized loss theorem and that the draft explicitly leaves
uniform loss control, growing resolution, trajectory matching, C14--C18,
the interacting limit, ledger and score open.

These are internal AI reviews, not external human refereeing or formal proof
verification.
