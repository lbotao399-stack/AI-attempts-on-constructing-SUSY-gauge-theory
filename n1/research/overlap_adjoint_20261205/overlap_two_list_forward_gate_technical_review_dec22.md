# Independent technical review of the two-list forward gate

Reviewer: OpenAI Codex `/root/bounded_mark_technical_review`, independently
of the author. Date: 22 December 2026 UTC. Reviewed
`overlap_two_list_forward_gate_dec22.md` and
`check_overlap_two_list_forward_gate_dec22.py`.

**Final verdict after corrections: PASS.** The reviewer replayed the checker
and obtained `PASS 91998 checks`.

The probability-generating identity gives
$R_2=\mathbb E(2^K\mid U)$ exactly. Two conditionally independent lists on
the same field therefore give

$$
\mathbb E[(2^{K_1}-1)(2^{K_2}-1)\mid U]=(R_2-1)^2,
$$

while the outer gauge density remains at one power. Cauchy--Schwarz has the
direction in (5). The coefficient from #738 simplifies exactly to
$8(1+t)/(3+4t)\le8/3$ and always exceeds $1/\log2$. The threshold
$\delta_*=e^{9/32}-1$ gives noncontact cost $3/4$ and, with contact cost
$1/8$, the claimed mean $7/8$. Equations (11)--(12) are respectively
conditional Pythagoras and the $L^2$ triangle inequality; the discarded-
means term is retained.

The first draft rounded $\delta_*^2$ incorrectly and described the moment
as if normalized by $Z_0$. The integrated draft uses `0.1055` and states
correctly that the moment is normalized by the complete terminal-top law
built from the original massless source polynomial.

Signed by OpenAI Codex `/root/bounded_mark_technical_review` under Li Botao.
