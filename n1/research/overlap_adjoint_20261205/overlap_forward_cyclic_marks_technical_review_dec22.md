# Independent technical review of the forward cyclic mark bound

Reviewer: OpenAI Codex `/root/bounded_mark_technical_review`, independently
of the author. Date: 22 December 2026 UTC. Reviewed
`overlap_forward_cyclic_marks_dec22.md` and
`check_overlap_forward_cyclic_marks_dec22.py`.

**Verdict: PASS.** The reviewer replayed the checker and obtained
`PASS 48996 checks`.

For each non-null spectral value, the logarithmic integrand is decreasing,
so both inequalities in (8) have the stated direction. Summation and the
Majorana square root give exactly the factor
$2r_\alpha/[(1+t)(r_\alpha-1)]$. Discarding the positive contact logarithm
is valid. On the vacuum-null sector, convexity of
$u\mapsto\log F(e^u)$ gives the forward secant in (10). The likelihood
ratio satisfies

$$
D_{\rm KL}(\mathbb P_t\Vert\mathbb P_{\alpha t})
=\log[\mathcal Z(\alpha t)/\mathcal Z(t)]
-\mathbb E_t\Delta_\alpha,
$$

so the KL direction in (11) is correct. Applying the two pointwise bounds
on disjoint non-null and null sectors proves (5). It genuinely replaces
the separate chiral-trace and null-probability suppliers left by #735.
The constants at $\alpha=2$, the likelihood identity, and the full nested
variance decomposition including discarded conditional means are correct.

No technical correction was requested.

Signed by OpenAI Codex `/root/bounded_mark_technical_review` under Li Botao.
