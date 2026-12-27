# Scientific review of the return to a physical test

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08,
D09, E12.2, E14.2, F05 and F06. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Selection.

**ACCEPT [Return §§1–3](overlap_full_action_return_dec26.md)**
at blob **b6feb990635d49475411435d7399f062e56ea721**
under the stated hypotheses. All nine local pins match disk.
Eight agree with **8fe34ccf818e7750409273e3bd343a27caa83c1f**,
including [Columns](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50**,
[Short](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2** and
[Limits](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**.
The ninth is [Flux](overlap_full_action_flux_dec26.md)
**9316e4b64ba9e0dbcae94c8efed73b8657c4bad3**.
I checked the support and ordered transfer in Proposition
118.6 and Lemma 118.7 on pp. 954–955 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

## 1. Projected inverse

In Columns (6), $\gamma\le\alpha$ implies
$d'+|\alpha|\le d+|\gamma|$. Thus for the projection
in Return (1),
$$
 \Pi_{\ge b}\mathcal M_s
 =\Pi_{\ge b}\mathcal M_s\Pi_{\ge b}.
$$
No commutation with the projection is required.
For fixed top $w$, Step (1) and
$t_s/t_{s+1}=(x_{s+1}/x_s)^{1/2}S_s/S_{s+1}$
bound the diagonal multiplier in Columns (2).
The bounds in Columns (5) are per block and only
finitely many blocks occur at this fixed top.
For a surviving input the column scale is bounded by
$4^{|\gamma|}L^{-d-|\gamma|}\le4^{|\gamma|}L^{-b}$.
Hence in the $\rho$ units,
$$
 \|\Pi_{\ge b}M_{r,q}^4\mathcal M_r\cdots\mathcal M_{q-1}\|
 \le C_w^{q-r} M_{r,q}^{4-b}.
$$
This is the inverse order of Columns (7). On each late
step $C_w\le L_{s+1}^{\delta/3}$, and the finitely many
earlier steps have fixed cost. Also
$x_q=x_0+11\log M/(3\pi^2)$ gives
$b_q^{2w}\le C_{\delta,w}M^{\delta/3}$.

Since $\rho_q=b_q^2a_q$, the forward matrix in Short
has its output row $(d,\gamma)$ multiplied by
$b_q^{2|\gamma|}$. Its inverse has the reciprocal
on the input column. Both diagonal changes preserve
total dimension. This gives (1) with Columns (8).
At each fixed $q$ both products with the inverse
remain the identity in the selected limits.
All lower subspaces are invariant under both maps,
by finite-dimensional invertibility on each of them.

## 2. Returning the derivatives

The factor $a_r^{-4}$ in Short (4) cancels the physical
reference factor of Products (3). Subtracting expectations
is linear. A quotient operation as in Return §2 can be
lifted once at each new basis direction at its first
eligible top, since Flux (1) uses the same tests at each
top. Applied to the physical component of dimension $b$,
its fixed norm costs a constant. The remaining powers are
$$
 M^{4-b+\epsilon} M^{w-4+2\epsilon}
       =M^{w-b+3\epsilon}.
$$

For one label the factorial ratio of Columns (6) is
one. Raising both the incoming and outgoing profile
indices by $\beta$ leaves the block unchanged except
for $(\rho_{s+1}/\rho_s)^{|\beta|}$. This comparison
uses inputs with room for $|\beta|$ further derivatives.
Every output has that room as well. In the inverse
steps of Columns (7) the reciprocal factors telescope
to $(\rho_r/\rho_s)^{|\beta|}$. The test in the lift
at $s$ contributes $\rho_s^{|\beta|}$ for the added
derivatives. Thus at the fixed output reference $r$ the
coefficient for raising slot $\gamma$ to $\gamma+\beta$
in (5) is exactly
$$
 \frac{(-a_q/\rho_r)^{|\beta|}}{\beta!}
          \int u^\beta\psi(u)\,d^4u .
$$
The sign comes from $g(y-a_qu)$. The change of variables
cancels $a_q^{-4}$ before differentiating this expression.

Choose a fixed compact enlargement of the support of
$g$ disjoint from $W$. For large $q$ this contains
the supports of all integrated profiles and remainders.
The revised proof uses Limits §§1, 4, (8) with Short §1.
This supplies continuity in four-space. Limits (1) alone
had a constant depending on the period. Differentiating
the translated $g$ pays for $\gamma$ in this fixed
seminorm. Each retained term satisfies
$$
 d'+|\gamma+\beta|\le b+\sigma+w-b=w+\sigma.
$$
The remainder has the factor
$$
 M^{w-b+3\epsilon}a_q^{w-b+1}
       =a_0^{w-b+1}M^{-1+3\epsilon}.
$$
For an input of top $w-1$ the operation is only needed
through $w-1$. The coefficient still carries the larger
power in (2). Stopping at $w-1-b$ would leave the
bound $a_0^{w-b}M^{3\epsilon}$ before the $P_q$ factors.
For example if $g(y)=y_1^{w-b}$ near zero and $\psi$
has nonzero moment of that order, the omitted term
at zero times $M^{w-b}$ equals
$(-a_0)^{w-b}\int u_1^{w-b}\psi(u)\,d^4u$.
The extra order is essential in general.

## 3. Checks and scope

I used **git hash-object**, **git rev-parse**, **git diff**,
**sed**, **rg**, **python3 -I -B -W error** and
**python3.13 -I -B -W error**. The
[Schedule](check_overlap_schedule_dec26.py),
[Schedule review](check_overlap_schedule_review_dec26.py)
and [Short](check_overlap_schedule_short_distance_dec26.py)
checks passed. In four exact rational models with
40 coordinates and three noncommuting steps I checked
both inverse products, twelve projections and 288 profile
shifts in the converted units. I also checked 990 Taylor
identities on four-variable monomials using unit-box
moments and 36 nonvanishing omitted terms. These are
finite tests. I took the analytic packet estimates as
hypotheses.

The conclusion is a test-independent direction for each
$q$ and an error bound for each fixed separated test.
It gives no uniform bound on the individual coefficients,
extension of a physical operation above its assumed
domain, contact formula or spectral gap. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
