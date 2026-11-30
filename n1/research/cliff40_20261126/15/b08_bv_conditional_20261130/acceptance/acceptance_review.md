# Acceptance review: conditional covariance and the complete two-mass source difference

30 November 2026 UTC. Human operator: Li Botao.
Acceptance reviewer: ChatGPT, GPT-6 Astra Pro, `/root/conditional_scope`.
Input PR #239: `68306a29bb3d471f80a9a26ea6eef71748582087`,
tree `861cfa68c2399b576c5045c969661a8b6559d950`.
Issue 149, task `cliff40-15`, independent Wilson–Majorana BV/QME line.

**Decision.** Accept the two stated bounded calculations: the complete
conditional source-covariance estimate at the actual current norm, and
the complete two-mass joint-center source-polynomial comparison.
The actual conditional factors and signed means remain unevaluated.
Neither endpoint signs with determinant exclusion nor an original
admissible small-ratio sequence is established. New completion credit
is zero. The reviewed score remains \(1011/25=40.44\); the target
\(809/20=40.45\) is not established.

## 1. Original family and normalization

The unchanged parameters are

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad g_N^2=1/\log N,\quad\beta_N=4\log N,
\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]

Every original electric and magnetic clover coefficient, both electric
boundary pieces, the complete spinor and color source, the ordered
canonical density and every Wilson, scalar, cubic and coincident source
contact remain. Both thermal arcs and independent histories remain.
The original positive-current normalization is

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2>0.
\tag{2}
\]

All current weights, including every ordered equal-eigenvalue pair,
remain in (2). The complete parity basis preserves every state in
every momentum orbit \(\{p,-p\}\); generic fixed-momentum states
are not simultaneously assigned a parity. The two histories have
independent copies of the complete orbit sum. The Pfaffian is retained
as its original signed source polynomial on every singular chart.
No vacuum or unweighted Haar norm replaces \((Z_Nc_2)^2\).

## 2. The two bounded results

The [conditional calculation](../conditional/complete_conditional_current_covariance.md)
starts from (2). Its equation (6) separates two signed between-gap
covariances from the full within-gap source covariance. Equation (7)
keeps both parity probabilities and the difference of the two complete
conditional electric means. Conditioning on both labels does not
delete the covariance between those means.

The full current moment used in its main bound is exactly

\[
\operatorname{mean}_{c_2}[\sinh^2E_{rs}]
=\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}.
\tag{3}
\]

Here \(\operatorname{mean}_{c_2}\) is the complete probability sum
defined in conditional equation (3), and \(E_{rs}\) is the original
transfer gap. Both neighboring separations use the same physical
partition and source marks. The zero-gap current remains in the
denominator. Conditional equation (11) bounds the within-gap term
by the product of this current variance deficit and the complete
electric Gram deficit, retaining the factor \(G_+/c_2\).
The full electric Gram remains an upper bound for the scalar ratio's
second moment, with every electric-only transition at zero current
included. No sign or small value of either deficit is assumed.

The derivative-current version retains exactly
\((G_+/c_2)^2\), where \(G_+=-\partial_0^cc_2>0\).
Its conditional probabilities agree with the primary ones at each
positive gap. Its finite second-moment bounds do not require a lower
gap. These are complete current-relative estimates, but their
physical values do not yet dominate or sign the remaining between-gap
terms. The original gamma-zero-weighted history mismatch also remains:

\[
(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2.
\tag{4}
\]

At fixed gap and parity its conditional mean still contains the
geometric transfer factor \(\lambda_r\lambda_s\). The equation
\(P=0\) does not cancel (4).

The [two-mass calculation](../mass/complete_two_mass_center_resolvent.md)
retains both the full resolvent product and the oriented Pfaffian
density difference. Their sum has the original source-polynomial
continuation at singular endpoints. Its finite scalar-source sum
contains every nilpotent term and all source contacts. The joint-center
identity retains all eight responses from the four original signed
source products, the Wilson exponential and its sinh factor, and both
independent histories. Its normalized comparison also includes the
difference of the two actual \((Z_Nc_2)^2\) denominators.

The four scalar-inserted signed source products survive at a numerator
zero. The scalar Ward contact cancels the apparent positive bare-mass
Wronskian term. Positive density order in its exact transfer convention
does not order these inserted products. A signed mass difference
would still need an actual absolute endpoint anchor. Neither the
signed difference nor that anchor has been estimated here.

## 3. Complete unchanged physical acceptance

The frozen parent criterion requires actual physical masses on the
prescribed interacting coupling data at every required cutoff, in a
verified mass domain, either with the original Ward mass zero or with
the original sufficient controlled residual. Fixed-period ordered
weak-coupling roots are insufficient. If a fixed physical output
coupling is prescribed, the same mass search must satisfy that output
coupling constraint; holding another parameter fixed does not meet it.

The original Ward identities remain

\[
\begin{aligned}
\frac{2P}{Z_N^2}
 &=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2,\\
2\delta&=W+c_1b_2-c_2b_1,\\
W&=c_1\partial_0^cc_1-c_2\partial_0^cc_2>0.
\end{aligned}
\tag{5}
\]

An actual opposite-sign bracket may have either orientation. The
displayed negative-lower and positive-upper sides in the frozen
child criteria are retained verbatim by the canonical audit; no
child is declared complete here. The unchanged parent also permits a
complete alternative existence proof, including a reversed bracket
with the full admissibility proof or a controlled-residual construction.
No mandatory mass monotonicity, cap endpoints, unique root or exact
root at every cutoff is added.

Let \(A\) retain its inherited complete electric derivative norm
and \(C\) its signed electric–magnetic derivative contraction.
The original determinant obeys

\[
\delta=\frac{W(A+C)}{G_+}
       +\frac{c_1P}{Z_N^2G_+},
\qquad
P=0\Longrightarrow
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac{W}{c_2^2}\frac{A+C}{G_+}.
\tag{6}
\]

An actual nonzero signed mean \((A+C)/G_+\) excludes a common
zero; either sign is admissible. A quantitative determinant margin
requires the absolute value of the complete product in (6).
Positivity of \(A\), finite conditional variances, or the strict
but unquantified \(W>0\) is insufficient. The stronger \(C>0\)
condition is not added. A statement restricted to an empty or only
hypothetical zero set does not construct an admissible mass.

The original regular-set alternative is exactly

\[
\frac{P}{\widehat\delta}
=\frac{mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
       {W+c_1b_2-c_2b_1},
\qquad
N\left|\frac{P}{\widehat\delta}\right|\longrightarrow0.
\tag{7}
\]

For every positive physical precision, all sufficiently large required
cutoffs must admit a regular mass with smaller original \(N\)-scaled
residual. The actual choices or effective selection data needed by
the construction must be supplied. The required regulator family,
mass window and common coupling data remain fixed. No favorable
subsequence may replace a larger prescribed cutoff family.

An originally permitted removable common zero requires the full
relative vanishing orders and nearby regular prescription. A common
zero itself is not an admissible root. No stronger residual rate,
nonzero slope, uniformly bounded mixing or physical transfer gap is
imposed. Uniform compatibility as an interacting trajectory and the
complete critical locality/source domain remain B08.4 and B08.5;
this packet neither requires nor discharges them.

## 4. Attribution, review and finite replay

There are two primary method groups: the complete conditional-current
calculation and the complete two-mass source comparison. The signed
scope and acceptance records introduce zero primary groups, zero
diagnostic groups and zero credit. The inherited longitudinal,
physical parity, adjoint and scalar-contact identities are not
counted again.

The distinct component reviews are
[the conditional review by `/root/mass_difference`](../reviews/mass_conditional_review.md)
and [the mass review by `/root/conditional_gap`](../reviews/gap_mass_review.md).
This acceptance reviewer authored the signed scope note and suggested
only the auxiliary coth second-moment inequality in conditional
equation (14); this is disclosed contributor verification for that
inequality. The main conditional bound was independently derived by
its author. The additional
[source-scope review](../reviews/conditional_scope_review.md)
records all contributions, the full-source audit and the mass transfer
representation clarification. These are internal AI reviews.

Both frozen component verifiers were replayed in read-only mode. They
check their exact complete-contraction and Grassmann identities,
source hashes and deterministic receipts. Their algebraic fixtures
do not replace the physical transfer spectrum or interacting source
integrals. They do not establish a cutoff-uniform physical sign,
determinant margin or residual sequence. No external human refereeing
or proof-assistant certification is claimed.

## 5. Canonical disposition

The coordinator's independent `canonical_input_audit.json` retains
the full original parent and route-specific clauses and every
remaining child clause. It verifies the protected ledger, refinement
and assessment source identities. The 75 root milestones, 86 atomic
leaves and total weight 100 are unchanged; the exact route totals are
\(25\), \(26\) and \(1011/25\).

| Original entry | Exact weight | Decision |
|---|---:|---|
| B08.3.3, complete negative numerator signal | \(1/25\) | Open |
| B08.3.4, complete same-family positive signal | \(1/25\) | Open |
| B08.3.5, actual admissibility or controlled residual with all quantifiers | \(2/25\) | Open |

The three component registries contain 27 declarations of 20 whole
inherited source paths, representing 16 distinct original blobs.
The sources are referenced in place; no new source copies or altered
original coefficients are introduced. Both scientific histories stay
independent. The direct Ward lane, ledger and acceptance criteria
remain unchanged.

The next required physical estimate is a signed comparison for the
complete conditional terms or the complete two-mass source integral
at the actual current signal, together with the original electric
mean and admissibility control. The present exact formulas identify
those signed targets; they do not establish their required margins.
