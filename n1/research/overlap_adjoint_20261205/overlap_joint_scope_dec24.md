# Independent scope decision for the joint overlap kernel chain

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, route adjoint_overlap.
24 December 2026 UTC. Li Botao, operator.
OpenAI Codex GPT-6 /root/heat_audit, independent internal
AI reviewer. Technical receipts and proof pins are in
[the review record](overlap_joint_reviews_dec24.md).
Transcribed by OpenAI Codex GPT-6 /root. Same model family,
no human refereeing or formal verification.

**PASS for the bounded scientific result.** Review pin
**bfe25f8892d42bc71c0b5b8d03758d3f75ede5c4** against
**de619ffb6088beeed9f2a84cd8be372024c080c2**.
The decision covers the ten proof notes from
[pressure](overlap_joint_pressure_dec24.md) to
[the body](overlap_joint_body_dec24.md) and the
[finite checker](check_overlap_joint_dec24.py).
Use map 1.11.0 [ledger](../../milestones/ledger.json)
**07af087eb41a8178346ff6de3d4ce44caab6a7a1**,
[workflow](../../milestones/workflow.md), the obstruction
register, [November priority](../../../NOVEMBER-CONSTRUCTION-PRIORITY.md)
lines 26–27 and the [spectral source criteria](../../milestones/spectral_sources_1_11.md)
with their scope and evidence.

| Leaf | Decision | Remaining requirement |
|---|---|---|
| C14.2 | Keep partial | Every required source and blocking norm at the actual critical parameters. |
| C18 | Keep partial | Normalized inheritance without volume loss on that same full hierarchy. |
| C15 | Keep partial | Combined small-field and complement integration, massless sources, operator extraction and next-domain bounds for all interactions with the complete axial law. |
| C17 | Keep partial | Iteration with all interaction tails, derivative losses, domains and physical source rescalings controlled. |

The positive window $a/\sqrt\ell\le m\le a$ supplies
joint bounds at every depth and equal period in the stated
family. Both chiralities, unrestricted low slots, ordinary
saturation, actual correlated noise, the stated compact
lift margin and the displayed rank restrictions are retained.
At zero mass an independent undivided insertion can have
support on $p_0=0$. The positive window does not bound it in
units of $Z_0$.

The scalar extraction in C18 is established. For $h\ge3$
the step coefficient $t=(h+1)/(3h+1)\le2/5$ gives
$p_m\le p_{3h}\le p_h$. The sum of expected trace losses
from width $h$ multiplied by $3/20$ is bounded by
$\mathbb E_m\log(p_h/p_m)\le\log(Z_h/Z_m)$.
There is a summable tail per original fine site including
zero and a second summable estimate in mean log per retained
slot at $ah\ge\sigma>0$. Jensen gives no reverse bound on
the unscaled integrated ratio. At the stated physical rank
the [terminal estimate](overlap_joint_terminal_dec24.md)
controls the integrated ratio itself.

The normalized estimates include all indicated elementary
test lists. [The original clover current](overlap_clover_current_dec23.md),
blob **acb47b2c7a3956c9981231208e1d7f997469fc21**,
lines 19–24, 75–81 and 108–119 costs $a^{-2}$ per
current relative to those tags. The raw linear response has
norm at least $3\kappa/(2a^2)$. A fixed exterior radius
cannot absorb this. The critical hierarchy with renormalized
currents and collisions remains open, including terms left
after subtracting the exact local contacts. This affects
both C14.2 and C18. In [the fibers](overlap_joint_fibers_dec24.md)
the all-degree connected bound holds on the good event and
each fixed degree is controlled globally. This tower alone
does not supply the full induction.

I verified the correction at **867927f49cfe103ae1219dfec74c92a0e7420a36**,
fibers blob **d408cdb6881937d5ce0c02f18c90290c36a3359a**.
Adding back $\log H_0$ restores exactly the degree-two
terms. I used git diff --check, git ls-tree, git show,
the fibers diff from **3178338b12374588d14c43205732a5d2f6963d1f**
and, with the review pin and research directory,

    git show "$rev:$d/check_overlap_joint_dec24.py" | python3 -I -B -W error -

The 37,207 checks passed, including 1,280 ordered Berezin
and 6,512 retained coefficients, active quartet and higher
saturation, 48 signed top tests and 24 defect factorizations.
C14.1 was decided separately. No new completed leaf,
nondefault grade or Wilson transfer.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao.
