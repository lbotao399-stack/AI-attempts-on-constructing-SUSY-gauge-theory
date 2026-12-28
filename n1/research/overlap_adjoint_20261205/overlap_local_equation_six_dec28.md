# The full six-dimensional reading of each local equation response

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **9e9100967170b774d7e75e95f0bd36f1b91caf20**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Equation (1)–(6)](overlap_local_equation_rows_dec28.md)
  **2ec96b8f9eaacf4e85450352b81b3383e5bb5265**.
* [Pairs (1) and §§2–5](overlap_local_pairs_dec28.md)
  **5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3**.
* [Graph §§1–4](overlap_local_pair_graph_dec28.md)
  **d4a822ddc90f02618319e2c82b346e1d887d2099**.
* [Mass (1)–(5)](overlap_ward_mass_retained_dec28.md)
  **0f259f23f73aeeabee22681076625f26198c4c84**.
* [Tests (1) and §6](overlap_ward_physical_tests_dec28.md)
  **0eda90cd6b46283f7976103df5f25e05dc4898c9**.
* [Bilinear (1)](overlap_bilinear_measured_contact_dec27.md)
  **de558f8f22bb2a9fc66af3b17f275a7d124ea5a7**.
* [Moments §2](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products §§1–3](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Breaking (1)–(5)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Local §§1–2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Startup §§2–4](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Action (2)–(5)](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Rows §§2–4](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Count §1](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Schedule §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Raw (1)–(2)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.

## 1. Only the six on-site bilinears are needed at a single hit

Take Equation §1 with the same prescribed extra centered
coordinates at fixed positive distance from the physical
supports and $J$ extra prescribed output columns. Keep the
entire measured graph. Require the equation profiles to be
smooth on their spin lifts. Keep the sixteen original local
gauge stencils of Moments, including the polar and frame
choices at deficient rank. Ordinary profiles in Equation
can still be bounded deterministic site weights. Use $a=a_N$,
$M=a_0/a$, $m_s=a_0/a_s$, $H_s=M/m_s$, $y=x_N$, the selected
period $d$ and retained level $t$. Every bound permits the
indicated arbitrarily small positive loss at fixed order.

For a physical occurrence with profile $f$ and a local equation
label with profile $b$, take one component of its single direct
hit in Equation §2. Use linearity for the spin and color
tensors. Write $a\mathcal R$ for this entire hit before its
vacuum subtraction, as in Mass §1. Thus its two tests are
$f(ao)$ at its physical root $o$ and $b(av)$ at the actual
incident slot $v$. A central derivative already on $f$
stays on that profile. For the same two arguments write
$\mathcal D_N$ for the diagonal lift of Columns at top
weight three. It has just the product $fb$ on the physical
root. Its coordinate norm uses the original two-slot weight
$h_N^2$. In particular $\mathcal D_N$ here is a raw
stencil, with the coefficient conversion of Mass §1.

We construct a single vector $\mathsf w$ of the six
weight-three readings per component, independent of the
profiles and spectators, with
$|\mathsf w|\le C_\epsilon M^\epsilon$.
In Equation §1 replace $R$ by

$$
                         a\mathcal D_N[\mathsf w].                 \tag{1}
$$

The reading space is exactly the span of the two mass
matrices $CP_\pm$ and four axial matrices $C\gamma_\mu\gamma_5$
of Bilinear (1), with the charge matrix $C$ and chiral
projections $P_\pm$. Use the original placement at $N$,
and the original slot and source convention. In particular,
for a cubic use the signs of Equation §2 in the operator
list. Conversion of a two-operator word to field order
has the minus of Bilinear §1. The common sign relating
the linear and cubic physical stencils is already present,
as in Tests §1. There is no separate sign change on the
projected pair.

Let $\mathcal A$ be the signed assignments of Equation §1
and $\mathcal A_3$ those same assignments with (1), leaving
the actual triple numbers and untouched physical rows
unchanged. For every fixed subset $I$ and every
$\epsilon>0$, in total variation in the same convention,

$$
 \boxed{\begin{aligned}
 \|[\mathcal A-\mathcal A_3]_I\|_{\rm TV}
                     &\le C_\epsilon M^{-5J/2-1+\epsilon},\\
 \|[e^{-P}Y-e^B\mathcal A_3]_I\|_{\rm TV}
                     &\le C_\epsilon M^{-5J/2-2/15+\epsilon}.
 \end{aligned}}                                                    \tag{2}
$$

Here $Y,P,B$ are the full local coefficient and pair numbers
of Pairs §1 with the observations of Graph. If all
elementary profiles are smooth one may use the local
pair choices of Pairs §5. For any physical occurrence
which is just a clover current in Raw §1, one can use
**zero** in (1) with the same bounds. The scalar pair
of this current is still included in $P$.

## 2. The first step with the local choice held

Use the first integration of Equation §3 before evaluating
the two profiles. Keep the actual test arguments with the
assigned root and their lifted signs on each support. Use the
norm of Columns (1) with one derivative in each position for
weight three, two distance moments and six ordered gauge
derivatives as in Local §2. This restriction is on the
new marked term alone. All fitted, unmarked steps and the
columns $\mathcal D_s$ remain those of the original schedule.

At this first step use no reading at all on a raw Borel term.
For the product test supremum on each support retain the
assigned arguments inside the hull, also on every term of
the differentiated grouped kernel. Only the value of the
profile is needed at the microscopic input. Fixed physical
spin transitions can be applied before taking absolute
values. The proof of Equation (2), single hit, thus
bounds the image of $\mathcal R$ by $C_\epsilon M^\epsilon$
per parent after the child sum. In particular:

* The derivative at a specified link in the grouped chain
  leaves the two fixed-end sums of Startup §3. Insertion
  of the stencil at the slot adds a fixed enlargement to
  the cover. Retain this slot as a test argument also in
  terms in which no exterior letter is left there.
* For all the local color choices use the union of held
  arguments of Local §2 in each copy. With the links held,
  the derivatives through order six on the marginal use
  Gaussian moments through degree twelve and are bounded
  before applying the test on those links. In a force term
  at a failed face use the product with its own collar
  before the estimate of Startup §2. These operations
  cost only first-step factors of Local and Startup.
  They do not differentiate a rank decision.
* The $M^{-1}$ in Equation (2) is paid by $a$ outside
  $\mathcal R$. The single first ratio, its fourth power
  from the child count and the first output reserves
  cost at most $C_\epsilon M^\epsilon$ by Schedule. Keep
  the numerical extraction separate.

Consequently the linear reading can start at $N-1$ on
a regular and exceptional marked array of the same kind
as the later arrays. Each of the sixteen stencils is
translated with the site, including its ordered face
choices. Following Columns §3 translate a parent and
all its descendants together. The constant test reading
is common to all parents. Only translation is needed,
so no invariance of a selected spatial frame under
permutation of directions is being assumed. A seam
uses the signs of both odd test arguments. They
multiply to the even transition on the diagonal.

## 3. The complete reading after the first integration

Use $\mathcal P$ from Columns §1 at $\bar w=3$ on these
two arguments. The only allowed order is $(3,0)$,
so this is $P_3$ on the constant test. Use the original
$\mathcal D_s$ started at $N$. It obeys
$\mathcal P\mathcal D_s=1$ by Columns (4)–(6), also in
the restricted norm since the reading uses the same short
terms, slot weights and constant profiles.

We spell out the needed zero-reading estimate with these
fixed orders. At ratio $L=L_{s+1}$ an even increment of
zero $\mathcal P$ has the bound $C_j L^{-4}$ per prescribed
child, $j=J_{s+1}$. Use the proof of Local §2 through its
short expansion, with the same exceptional and contracted
terms. In the short part without slots the constant has
already been extracted. The linear differential vanishes by
color. The two curvature costs $L^{-2}$ give $L^{-4}$
as there. Four or more open slots cost at most $C_j L^{-6}$.
For exactly two slots the constant spinor terms on the
flat background with constant profiles give the reading
$P_3$. Sum this part at the input root before taking
absolute values. It vanishes. A first slot difference
or an additional one-form already costs $C_j L^{-1}$
on top of $L^{-3}$ by Columns §2. With
$\rho_s=b_s^2 a_s$, $b_s=\lceil(\log x_s)^2\rceil$,
the two-position test minus its value on that root
costs at most

$$
             C(1+n)\rho_{s+1}/\rho_s
                         \le 4 C(1+n)/L
$$

in the input test norm, for cover size $n$. Use the
mean-value bound in each argument on the lifted hull,
and the derivative weights themselves on the differentiated
terms. The cover reserve pays for $1+n$. Long inputs,
the complementary lifts and the indicator changes use the
direct estimates of Columns §2. The argument requires only
the first slot differences and the even scalar estimate
already retained in Local §2. In particular the distance
moments and six gauge derivatives there suffice. This
gives Columns (3) at the sole required top weight without
a growing number of derivatives on the new inputs.

Use the sum $\mathcal T_s$ over the $L^4$ children of
Products §2, and $\mathcal L_{s,i}$ of Columns (7)
with that count included. In the notation of Mass (1)
start with $Q_N=\mathcal R$ **before** any reading.
For $s=N-1,\ldots,0$, set

$$
 \begin{aligned}
 z_s&=\mathcal P\mathcal T_s Q_{s+1},
     &Q_s&=\mathcal T_s Q_{s+1}-\mathcal D_s[z_s],\\
 r_s&=\sum_{\substack{0\le i<s\\\mathrm{levels}}}
                        \mathcal L_{s,i}z_i,
     &\mathsf w&=r_N=
        \sum_{\substack{0\le i<N\\\mathrm{levels}}}
                        \mathcal L_{N,i}z_i.
 \end{aligned}                                                     \tag{3}
$$

All these maps are on the nonscalar arrays after
the numerical extraction. In particular the projection
at each subsequent step is applied to the sum with
**all** its child offsets. This construction retains
a possible neutral reading in the four axial coordinates
even if a particular choice of stencil breaks the
signed-permutation symmetry used in Mass case 2.

The first $Q_{N-1}$ and $z_{N-1}$ cost $C_\epsilon M^\epsilon$
by §2 and the projection bound. At all subsequent steps
$L^4L^{-4}=1$ before the pre-ratio constants. Products
of these constants over any interval are bounded by
$C_\epsilon M^\epsilon$ by Breaking (1) and Count §1,
with the finitely many low steps of Mass §2 costing
a constant. This argument includes a final larger
reserve for the step to a specified $s$. By Columns (8)
$\|\mathcal L_{s,i}\|\le C(a_i/a_s)^{-1/2}$,
whose sum over $i<s$ is bounded by
$C\sum_{\substack{k\ge1\\\mathrm{level\ differences}}}3^{-k/2}$.
The column norms of Columns (5) fit the arbitrary loss.
Consequently

$$
 |\mathsf w|+
 \sup_{\substack{0\le s<N\\\mathrm{levels}}}
       \big(\|Q_s\|+\|\mathcal D_s[r_s]\|\big)
                    \le C_\epsilon M^\epsilon .                   \tag{4}
$$

The image at $s<N$ of $\mathcal R-\mathcal D_N[\mathsf w]$
is exactly $Q_s-\mathcal D_s[r_s]$ in this recursion.
Indeed with
$\mathcal T_s\mathcal D_{s+1}
  =\mathcal D_s\mathcal L_{s+1,s}^{-1}$
from Columns (4)–(7) one obtains

$$
 \mathcal L_{s+1,s}^{-1}r_{s+1}
     =z_s+r_s,\qquad
 \mathcal T_s Q_{s+1}-\mathcal D_s[z_s+r_s]
     =Q_s-\mathcal D_s[r_s].
$$

This includes the first step since $r_N=\mathsf w$.
No cancellation at $N$ uses a derivative or a reading
of a Borel function.

## 4. The actual measures with several such replacements

For a fixed site at $s$ restrict the residual to the
full descendant set of this site, as in Equation §3.
Its increment after the factor $a$ costs
$C_\epsilon M^{-1+\epsilon}$ by (4). To pass to the
total over output anchors keep its distinguished site
in the support. The possible placements in a given
cover use its fixed polynomial and the spare weight,
exactly as in Graph §2. The identity just proved
is valid on this restricted group. At each intermediate
level above it the descendants fill every child group
of every participating ancestor. Neither equation
argument is independently restricted to the physical
root's descendant set. In particular the value of
$b$ on a displaced slot can come from outside this
set. The diagonal term uses $b$ at the physical root
because it is the common lift of the constant reading.

The unmarked vacuum of each of the six on-site fields
at each site is zero by Bilinear §1. Hence the
numerical subtraction distributed on the raw roots
in Equation §2 is exactly the subtraction needed for
the difference $R-a\mathcal D_N[\mathsf w]$.
By Graph §2 its remaining number at the cut has
the same $C_\epsilon M^{-1+\epsilon}$ bound.
At a terminal leaf the original single shift and
its number have this bound by Equation (2), and so
does its replacement by (4) and the raw two-slot
weight. For a clover current the original power
$M^{1/2}$ in Equation §3 improves to $M^{-1/2}$ by
Action §2 and Raw §1. Its hit thus costs
$C_\epsilon M^{-2+\epsilon}$ per root. The even
power in Equation (3) gives
$C_\epsilon M^{-2+\epsilon}H_s\le
 C_\epsilon M^{-1+\epsilon}$ with its subtraction,
justifying the optional zero replacement.

Telescope the single hits at fixed assignments.
Every unaffected new on-site field satisfies the
original bound $C_\epsilon M^\epsilon m_s^{-1}$
of Equation (3) by the same per-root estimate for
its two slots, or by subtraction of the residual
just bounded. The hypotheses for every comparison
of Equation §4 are unchanged. Each new stencil has
a smaller fixed support, the same parity and the
same assigned root. The retained large reserves
give the monomial costs of Cuts (4), and no
charge improvement is needed on any of these
groups. Keep the common first-site and clean
tests on a difference. Its successful action
and remaining number can then use (4) **before**
any absolute estimate. The failure payments and
the first-site counts of Rows §4 cost the same
arbitrary loss. One residual gives the extra
$M^{-1}$ on each telescoped term. The triple
numbers cost a subpower. This proves the first
line of (2). The second follows by Equation (1)
and the bounds on $B$ there.

Thus no dimension-four or derivative contact is needed
for the surviving nonscalar single hit at this accuracy.
The construction of $\mathsf w$ does not identify all
its physical limits. In particular the two-mass
calibration of Mass (4)–(5) and Tests (1) has its
specified probe and channel. The argument does not
give that calibration for a polar column or a chosen
spatial frame. The limits of the separate numerical
contacts, free transported elementary labels and
uniformity in the period are not proved. No grade change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
