# Independent review of the finite window and signed contact

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Window (1)–(6)](overlap_equation_window_dec27.md)
and [Contacts (1)–(12)](overlap_equation_contacts_dec27.md)
under their stated hypotheses.** The reviewed working-tree blobs are
**68bcb84064acff90227f226287d6f6ce0a05efb7** and
**6cedeb16068724934f00b64d74d5d7a1912d32c1** respectively.
I checked their 13 and 22 local pins against
**3f68a075aa5dadeddbc50ca90ef3c5e46a4ee26c** and the new files,
including [Coefficients](overlap_equation_coefficients_dec27.md)
blob **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
The November PDF has blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, antiperiodic spin on all four axes, trivial
imposed center, zero angle, fixed collar, positive exponent,
orientation, all saturations and one vacuum denominator.
Keep the actual unmarked fit and common linear placements.

## Window

At $r=N-m_*$, the floor in Coefficients (1) gives
$M_{0,N}^{1/3}/L\le M_{r,N}=L^{m_*}\le M_{0,N}^{1/3}$
and $a_r=a_0 M_{r,N}/M_{0,N}\le a_0 M_{0,N}^{-2/3}$.
Iterating [Breaking (4), (7)](overlap_schedule_breaking_dec26.md)
and multiplying by the ordered inverse gives
$$
 (\mathcal M_r\cdots\mathcal M_{N-1})^{-1}c_{r,N}^i
 =c_N^i+\sum_{\substack{r\le l<N\\\mathrm{levels}}}
     \mathcal M_{N-1}^{-1}\cdots\mathcal M_l^{-1} z_l .
$$
This counts the bare reading once and includes the child sum.
The ordinary unread bound, Breaking (10), pays $C_{J_k}L_k^{-3/2}$
against each $4\sqrt{L_k}$ in the inverse. For $l<r$ the upper
steps therefore cost $M_{r,N}^{-9/10}$ and the remaining sum
at most $\sum_{\substack{n\ge1\\\mathrm{lower\ steps}}}3^{-n}=1/2$.
The endpoint costs $C_{J_N}L^{9/10}$ fit $C M_{0,N}^{1/20}$
by the delays. The resulting exponent is
$-3/10+1/20=-1/4$. The two gauge denominators tend to one,
so bounded division gives Window (3), also on $q_N,k_1,\hat u$.

With $Z_N=k_1/(a_N\Lambda_N)$ unchanged, the full gauge term
uses [Rough (1)](overlap_channel_rough_dec27.md) and the
unmasked charge-plus bound in
[Support §3](overlap_regulator_support_dec27.md).
On [Parts (1)](overlap_schedule_regulator_parts_dec27.md)
the two current multipliers are
$-r_N(v_1-v_2/2)$ and $-k_1v_2/\hat u_2$, where
$r_N=k_1/(\hat u_1-\hat u_2/2)$. The latter can cost
$C\beta_N|v|$ by [Trace (2)](overlap_regulator_trace_dec27.md).
The full factor $1+\beta_N+\exp(C S_N^{1/2})$ fits
$C M_{0,N}^{1/20}$ since $S_N^{1/2}/\log M_{0,N}\to0$.
This yields $-1/5$ in Window (5). Subtraction of the actual
completed divergence and equation leaves the small remainder and
both charge-plus terms, hence $-1/20$ in (6).

For the trace quotient subtract the exact quotient times the
denominator error from the numerator error before dividing.
[Weights (2)](overlap_regulator_weights_dec27.md) bounds that
exact quotient. The changed denominator is still bounded below
by $c_d/\beta_N$, giving only one factor $\beta_N$.
The optional failed-region restriction pays the separate
exponential of Rough (3). In the coefficient calculation keep
the constant third column and restrict the three subtracted
rows. These are depth and coefficient bounds, with unchanged
normalization, unmarked fit and contact rules.

## The single deletion and its endpoints

[Deletions (1)](overlap_composite_contacts_dec25.md)
moves $DX$ across a word of length $p$ and the adjoint back
through $p-l$ letters. Thus $(-1)^p(-1)^{p-l}=(-1)^l$ acts
on $(D-1)C^{-1}$, giving $(-1)^{l-1}(1-D)C^{-1}$.
Multiply by $2f\gamma(F)P_+/(h_Nt_N)$ and keep both input
charges. This proves Contacts (1)–(2) without dividing by an
occupied amplitude. Field order adds $\mathrm i^2=-1$
relative to the deleted word. The uncentered formula uses
$-C^{-1}$ by [Bare Ward (7)](ward20_current_and_defect.md).

In [Incidence (1)](overlap_variation_incidence_dec27.md)
the full physical generating polynomial $T$ is even.
The two terms are $(\delta T)u_Y$ and $T\delta u_Y$ in that
order. A slot-free measurement removes only the latter.
On $T=\exp(\mathsf d+S)$ the deletion differentiates $S$
once, without differentiating any numerical correction.
For a hit sublist $A$, let $W_A$ have the weight in
Contacts (4) and $k$ be the total test derivative order.
[Products (6)](overlap_schedule_products_dec26.md) supplies
$W_A-9/2-k$ in powers of $M_{0,N}$ before arbitrarily small
losses. Breaking (12) adds $1/2$ for $Z_N$. The joining
chain has a summable rooted kernel, leaving $W_A-4-k$
as in [Null, Lemma 1](overlap_schedule_null_operators_dec26.md).

The fixed-word variation estimate in Breaking, Corollary 2,
plus [Graph §§1–3](overlap_variation_graph_dec27.md) and
Incidence §2 costs a fixed power of $M_{0,N}$ at fixed
$s,d,I$. The tail $\exp(-c(1+\log M_{0,N})^2)$ absorbs this
and every further prescribed power. The resulting physical
radius bounds the hit stencil relative to the insertion.
The remaining product is free. For an output hit this restricts
the fine endpoint only. The column may extend across its cell.
The graph is the prescribed shared graph with its original
endpoint rotations, joint draw and centered history. Limit
statements use the stabilized geometry and subsequent local
tests of [Limits §4](overlap_schedule_limits_dec26.md).

## Completed combination and normalization

For $R_N=-Z_N(\mathcal E_1-q_N\mathcal E_2)$, Parts (3)
and [Current §2](overlap_marginal_current_dec27.md) give
Contacts (5) exactly on deleting the incident terms, with
$-Z_N\operatorname{div}_N(\hat u/k_1)=J_N(\partial^c f)$.
Use this central derivative throughout. The raw equality (2)
and the incident terms in (6) combine to
$$
 \mathcal B'_N(Z_N b_i)
 =\mathcal B_N(Z_N b_i)
   -\frac{e_N^i}{q_N}\mathcal B_N(Z_N\mathcal E_1).
$$
The common charge-minus gauge coefficient is
$e_N^i-(e_N^i/q_N)q_N=0$. The same calculation on incident
terms alone gives (7). What remains in (8) includes
$+(e_N^i/q_N)\mathcal B_N(R_N)$ and the charge-plus term
with $b_i^{(+)}-e_N^i\mathcal E_2^{(+)}$.
The full equation used here includes the differentiated face,
both one-slot corrections and the cubic. Moving it through
the measured word requires the weak link derivative on the
whole law and the mixed deletion of Incidence (2), with
coefficient one after antisymmetrizing.

[Output (3)–(4)](overlap_variation_output_dec27.md) bounds
the completed remainders, giving (9). By
[Matrix (1)–(4)](overlap_original_current_matrix_dec27.md)
the flat multiplier is exactly $-\ell_N^i$.
The sharp multiplier and $e_N^i/q_N$ cost at most
$C S_N^{1/4}/\beta_N$. This gives (10), including the
shared failed mask by Rough (3). For the sum,
$$
 Z_N b-(1-1/q_N)Z_N\mathcal E_1
 =-R_N/q_N-Z_N O_1,\qquad
 -Z_N O_1=r_N J_N^\sharp(\partial^c f).
$$
The same algebra on the completed terms gives (11).
Subtracting the same deletion from the variation leaves
$$
 Z_N(\delta_{\mathcal E_1}/q_N-\delta_{\mathcal E_2})
 =-\delta_{R_N}/q_N.
$$
The link coefficient is unchanged.
Thus (11) minus the completed variation is the positive
derivative of [Physical Ward (1)–(3)](overlap_original_current_ward_dec27.md).
The ordinary derivative limit costs at most
$a_N^2\|\partial_\mu^3 f\|_{C^k}/6$ in the stated seminorm.
Here $q_N,r_N$ tend to one and the trace projection survives.

Window (5) controls changing the multiplier of the whole
gluino completion. There is no such estimate here for the
isolated raw deletion, the old unsubtracted gauge term or
the absolute calibration of [Rank (5)](overlap_gluino_rank_dec27.md).

I checked 49 exact noncommuting window products, 4,800 floor
cases, all six raw and incident identities symbolically and
6,820 components of Deletions (1) in Python 3.13.2 and
SymPy 1.14.0. The latter used every word of length zero
through four on four modes with five occupied projections
of ranks zero, two and four, including a mixed two-plane.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
