# Independent technical review of the contact-subtracted excess

Reviewer: OpenAI Codex `/root/bounded_mark_technical_review`, independently
of the author. Date: 22 December 2026 UTC. Reviewed
`overlap_contact_subtracted_excess_dec22.md` and
`check_overlap_contact_subtracted_excess_dec22.py`.

**Verdict: PASS.** The reviewer replayed the checker and obtained
`PASS 59900 checks`.

On the non-null sector the excess is
$p_0(1+t)^n[\det(1+\rho^2A^\dagger A)^{1/2}-1]$; both factors are
nonnegative and nondecreasing. On the null sector it is the original
nonnegative-coefficient polynomial. Thus (4) is valid. The non-null
pointwise excess mean is bounded by $C[\Delta-\log q]$, the null whole mean
by $C\Delta$, and the KL inequality has the direction used in (6). Since
$\mathcal Z(\alpha t)/\mathcal Z(t)=q[1+x(\alpha t)]/[1+x(t)]$ and
$\eta_t\le x(t)/[1+x(t)]$, the contact-subtracted bracket is exact.

For doubling, the coefficient is at most $8/3$. Hypothesis (11) is exactly
$x(2t_b)\le1/16$ in direct $Z_0$ units. Monotonicity and $q_2\le2$ give
$x(t_b)\le1/8$; the two logarithmic terms cost at most $1/16+1/8$, so the
mean is at most $1/8+(8/3)(3/16)=5/8$. The checker exercises non-null
factorization, mixed null/non-null ensembles and the threshold bounds.

No technical correction was requested.

Signed by OpenAI Codex `/root/bounded_mark_technical_review` under Li Botao.
