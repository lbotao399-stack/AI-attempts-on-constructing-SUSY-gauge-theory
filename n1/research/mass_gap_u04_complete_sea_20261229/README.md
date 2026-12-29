# The complete-line mass expansion and the retained vector on actual links

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · D01.2 · XuGap U1.U04, U08 and U09

Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author,
29 December 2026 UTC. [Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1a226944e8b074811350af4694e75e5d7d5790e5).

## The result

For the existing finite adjoint-overlap regulator, the Lean proofs
identify the complete-pair mass insertion on the massless exterior
functional with the actual massive source after the specified
rescaling. They include a configuration with a zero massless
Pfaffian. At fixed links every signed complete-line reading in
the expansion is real and nonnegative.

The application is to a whole vector of coefficients. Its norm
enters estimates for exceptional histories. The norm at positive
mass can be strictly smaller than the positive linear reading
used to bound it. The proof keeps the inequality and carries that
linear reading through the **same event** in every factor of a
mixed estimate. The row choices can see all the links and the
auxiliary variables. No assumption of independence is made.

In particular, let $T_m$ stand for the unscaled retained vector
and $T_m^{\rm phys}$ for the one after rescaling, with the
notation of [the norm calculation](norm.md). For any one
history event $E$, [`event_chain`](RetainedFlags.lean) gives

$$
 0\le \mathbb P_m(E)
 \le \int_E \|T_m^{\rm phys}\|\,d\alpha_m
 \le \int_E \|T_m\|\,d\alpha_m
 \le \int_E P_m(\varnothing)\,d\alpha_m .
$$

Here $d\alpha_m=g_\beta(U)\,d\lambda/\mathcal Z_m$.
The law $\lambda$ projects to product Haar before weighting.
The probability on the left has the additional factor $p_m$.
All the other readings already include the undivided Majorana
coefficient. The same partition function occurs exactly once.

## How to read the proof

| Step | Result and primary declarations |
|---|---|
| [Conventions and mass insertion](insertion.md) | `full_shift`, `inserted_equation`, `physical_equation`, `inserted_empty`, `source_rule` and `ordered_rule` |
| [Positive polynomial and its derivative](response.md) | `physical_moment`, `vacuum_sandwich`, `complete_derivative`, `vacuum_derivative`, `physical_response` and `normalizer_positive` |
| [Whole vector and one exterior coordinate](norm.md) | `duplicate_output`, `mixed_square`, `retained_chain`, `retained_mixed` and `direction_bound` |
| [Histories and arbitrary events](events.md) | `two_readings`, `history_inserted`, `history_physical`, `void_project` and `event_chain` |
| [Scientific scope](scope.md) | Identification with the written source formulas, remaining estimates and limits |
| [Replay](replay.md) | Pinned closure, strict Lean commands and independent finite controls |

All new formal declarations are in
`XuGap.OriginalMeasure.Occupied.Mass`.
The [46 local modules](verify.py) use 175
[pinned input modules](inputs.json). Two independent finite
controls run 67,275 exact checks. No cutoff-uniform estimate
for the interacting dynamics, physical mass gap or score
change is asserted here.

Signed by OpenAI Codex GPT-6 under Li Botao.
