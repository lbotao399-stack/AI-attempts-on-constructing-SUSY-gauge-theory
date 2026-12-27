# Orders, reflection radius and measured tests for the common physical prescription

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **232d38767ed2b5d65f395c4dae0afffce25257f7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
This supplement answers §5 of the [independent AI review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3c9b014d31aa13bc3e9c410446842cf9cca94cd9/n1/research/overlap_adjoint_20261205/overlap_schedule_review_claude_dec26.md),
blob **3d19e0b78335123c5b99584c9952d0ee784074d5**
in [PR 945](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/945).
It also corrects the contraction used in Fixed comparison §5 item 4.
Keep all analytic hypotheses of the cited results, in particular
November Theorems 8.1, 9.1, §§10–16, 48 and 118–120 at their stated
orders. We use the order of choices in §§16.1 and 48, pp. 194–195
and 401–402, also specified in §97.1, pp. 766–767. The gauge
estimates are used on the adjoint-overlap geometry with the
spin bounds below. No matter coefficients are taken from §97.

* [Fixed comparison (8)](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Ratio §§3,5](overlap_schedule_ratio_dec26.md)
  **da2614105c391e79be4e5a213805338f0ff91923**.
* [Window §§1–4](overlap_current_comparison_window_dec26.md)
  **30e69f27b1122fcdf20d753172373db4d7d575d8**.
* [Integration (1)–(8)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Spin history (1)–(7)](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary history §§1,2,5](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Physical trajectory §1](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Fixed integration (7)](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Fixed marks §§1–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Hierarchy §§1,4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Columns (1)–(7)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (1)–(9)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Reflection (1)–(14)](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Translations (2)–(9)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Variation (1)–(3)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Old variation (1)–(4)](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Local §§1,2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Passage §§1–5](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Ordinary §§1–4](overlap_joint_schedule_ordinary_dec26.md)
  **661f48fbbcb25b807c71b6268f17e5e6370aefa1**.
* [Table (1)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Joint (4)–(6)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Sewing (1)–(2)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Grid halves (1)–(7)](overlap_joint_schedule_halves_dec26.md)
  **9488b30ffc1686bfc4ad72498be5cf0289237307**.
* [Offsets (1)–(4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.

## 1. The simultaneous choices

At each step $s+1\to s$ set $j=J_{s+1}\ge6$,
$L=L(j)$, $J_s\in\{j-1,j\}$, $J_s\ge J_0$.
The derivative and moment orders in Integration
are $R_s=J_s+1$ and $P_s=J_s-2$. They can always
be taken at the outgoing index on either side.
Use $j$ gauge convolutions and $j-1$ spin convolutions
on the step. The fine projection includes the entire
history, by Spin history (1)–(2), even when its
orders are different. For each index allow both
incoming choices at that output. The gauge row,
its specified differences and stationary estimates
are those of November §§8–9, Stationary history
§§1–2,5. The flat spin bounds through $j-2$ are
Spin history §§1–4. Recovery constants and rates
for curved rows after fixing ratios are used only
at the later stage of that construction.

Before **any** ratio choose the finite orders, support
reserves and rates required before the ratios, including
the finite neighboring requirements. For instance the
leading constants $C_j$ in Columns (2), Ratio §3,
Reflection (4) and Variation (2) can all be enlarged
to one finite number per index independent of every
ratio, including earlier ratios. This uses the
pre-ratio bounds on both transitions, with the slot
weight on the finer side at both ends until the
output norm is decreased. Choose $A_j$ as in
Reflection (7), with $4C_j/A_j<1/256$. Include for
each index $i$ the lower bounds
$$
 \begin{aligned}
   2C_i &\le L(i)^{10^{-9}},\\
   \frac{16\max(A_i,A_{i+1})}{A_i L(i)} &<\frac1{256},
       &\frac{8C_i(A_i+1)}{L(i)}&<\frac1{256},&
         \frac{C_i}{L(i)}&<\frac1{256}.                            \tag{1}
 \end{aligned}
$$
The first gives both $C_i\le L(i)^{1/100}$
and $C_iL(i)^{-3}\le L(i)^{-3+10^{-9}}/2$.
Include every other pre-ratio lower bound of
the cited proofs. These are existence statements.
The integer $k(j)$ in Common (4) specifies
$L(j)=L_1^{k(j)}$ for the original ratio $L_1$.
One can choose these integers successively with
each dividing the next since $A_{i+1}$ is already
known when $L(i)$ is chosen. The integer in
$Q_s=32\cdot3^{k(J_s)}$ of Integration (2) is a
**different** choice, subsequent to the ratios.

Next choose the fixed-ratio constants, the weights
$h_s$ with $1\le h_{s+1}/h_s\le2$, mesh tests,
radii and recovery lengths in their cited order.
For each index include all finite constants and
reciprocals of positive rates used at that index
in Integration (3)–(4). Place the entrance delay at
the coarse end of the first step. Products of a
fixed number of scale polynomials there satisfy
the same estimates after enlarging the finite
list. Such an estimate is never iterated as a
bound independent of the number of factors.
Extend the preceding plateau as in Common §1,
including the terminal ramp and the required
comparison stretches. For the first index take
the starting original level $s_1$ sufficiently
large in the prescribed residue class. No upper
bound has been placed on its size or on the
length of any finite plateau.

Use the **same** massless bare coupling in Common
(1) for the two integrations at each retained
pair of a period $d$ and a cutoff. It is the
original fit of Physical trajectory §1 and can
depend on both $d$ and the cutoff. Take the
cutoff limit at fixed $d$ before the selected
volume limit. Keep periodic links, the four
antiperiodic spin axes, the total polynomial
over the index sectors and the trivial center
background.

## 2. Correction to the regular contraction

In item 4 of Fixed comparison §5 the expectation
preserved under rectangular substitution has
to be evaluated on the actual arguments at that
end. With $M$ the graph map of Ratio §5 and $P$
the orthogonal projection onto its range,
$PM=M$ and $MP=P$. On a raw creation followed by
a removal use $M$. For the regular start at $t$
the arguments are $(1-P)u$ and $Pv$, hence the
contraction is
$$
                    v^\dagger PM(1-P)u=v^\dagger(M-P)u .             \tag{2}
$$
In particular the rectangular substitution with
noise on regular letters transports the projected
functional of Ratio §5 and Window. It does not
give the raw contraction on that start. At fixed
order the subtracted block $P_{-+}$ has a
uniform analytic strip by Spin history. Its
kernel at separated endpoints of mesh
$L^{-2K}$ is bounded by $C\exp(-c L^{2K})$
on each fixed separated pair of profile boxes,
with the lift sum having the same bound after
reducing $c$. For any fixed power $b$,
$L^{2Kb}\exp(-cL^{2K})\le C_b L^{-2K}$.
A singleton contraction inside a pair cancels
in the connected difference. At the lower end
the bounded subtracted block obeys the same
absolute bound used there for the endpoint.
Thus (8) of Fixed comparison retains its stated
error. At varying orders use the actual widths
and the delays in Ratio §5 and Window instead.

## 3. The larger radius at reflection

**Lemma.** In the complex trial disks of Reflection
§2, the two connected expansions and the wave fit
are valid through orders $P_s,R_s$ with the incoming
bounds $2W_{s+1}$ on each residual,
$|v_{s+1}|\le2W_{s+1}/L$ and the stated short
zeros. At the top use the raw list of Reflection
§1. The conclusions are Reflection (4), with
$W_s$ of Reflection (2). In particular the norm
of the regular output, its remainder after
separating the scalar pair, the weighted wave
and the weighted kinetic shift are each bounded
by $C_j(W_s/L+L|v_{s+1}|)$.

**Proof.** Integration (5) states a bound on
smaller balls. Use instead the sums giving that
bound. Put $y=x_{s+1}$, $g=y^{-1/2}$ in this
proof. The inherited norm with the new pair
costs at most $C_jW_{s+1}$ before the polynomial
losses. Indeed $U_{s+1}$ is measured in its own
slot units. Reflection (3) gives
$$
       C_jW_{s+1}/g\le2C_j y^{-3/8}.
$$
The same smallness remains after multiplying by
any of the specified fixed products of scale
polynomials by Integration (4). This includes
the larger complex domains. At the top the
corresponding bound uses the fixed power of
$S_N$ times $x_N^{-1}$ of Reflection §1,
with repetitions of the same signed coordinate
removed in the raw exponential.

More precisely, take the small inverse polynomial
$\epsilon_*$ following Fixed integration (7).
After the polynomial and hit losses of §§3–4
there, choose its power so that the per-site hit
$B$ satisfies $4(2b+1)^4B\le1/2$ at both applications
of (7), including the exclusions in the second.
This is possible since the first sum costs at
most $2B$ and the extra losses are fixed powers
at this index. The same holds for the differentiated
sums by retaining their spare cover unit and
increasing the vertex constants before that
choice. The old $P_s,R_s$ cost no more than
the available orders at $s+1$. Fixed polynomial
losses on the enlarged inputs fit into this
allowance by the preceding estimate. Distinguish
one type of size $\eta\le g$ and majorize it at
$\epsilon_*$, increasing the other small types
from the bound $g$ to $\epsilon_*$. On undoing
these increases a term with a distinguished
occurrence and at least one more small vertex
costs at most
$$
     C\epsilon_*^{-2}\eta g
$$
times the remaining fixed polynomial factors.
This follows also when the first sum has only
one vertex and the second has two. It includes
two occurrences of the distinguished type since
$\eta^2\le\eta g$. Restore the seed exponential
when the second gain comes from a flag. Long
tails and the single regular occurrences retain
the bounds of Integration §2 and Reflection §2.
In particular the old short-zero estimate is
linear in the input norm and its constant uses
no upper bound on $W_{s+1}/w_{s+1}$. The
nonprincipal errors of size $p_s gW_{s+1}$
are at most $W_s/L$ by the delay and
$W_{s+1}\le2W_s$.

At the first step, if $p_{N-1}x_N^{-1}
S_N^{K_0(j)}$ is the rough single residual bound,
choose $K(j)$ in Reflection (2) large enough
that $2L p_{N-1} S_N^{K_0(j)}\le S_N^{K(j)}$.
Indeed the polynomial has fixed degree here
and $b_N\le S_N$ after delay. The bound is then
at most $W_{N-1}/L$. Choose the final entrance
threshold also for $S_N^{K(j)}\le x_N^{1/8}$.
There is no comparison of $K$ at different
cutoffs in this argument.

The surviving constant pair has multiplier
$L(h_s/h_{s+1})^2$ from the $L^4$ children
and two factors $L^{-3/2}h_s/h_{s+1}$.
Its error is $C_j|v_{s+1}|$ by the linear
calculation of Reflection §2. For
$\alpha=W_s/L+L|v_{s+1}|$ one has
$\alpha\le5W_s$. The wave disk
$32 C_w C_j\alpha/h_{s+1}^2$ of that section
therefore still fits the preceding smallness
estimate, also if the uniform upper bound on
$\alpha$ is used. Apply Integration (7) on
this disk and then (8) with error bound
$C_j\alpha$ in the weighted units. The
clipped terms cost at most
$5 C'_j(1+b_{s+1})^{C'_j}W_s/t_s$ on the
failed arguments. This tends to zero since
$W_s/t_s\le2x_s^{-3/8}/S_s$. The flag
packing is unchanged. This proves the lemma.
The contraction on the trial variables is
then Reflection §3 with (1).

## 4. Fixed orders for the measured inputs

Thermal-spin linear and nonlinear estimates in
the references of Columns are used with the
four-axis transfer of Hierarchy §§1,4 for the
low fields and the signed version of Fixed
marks Propositions 1 and 2 for all weights.
The field reading is imposed only from its
reference level $r_w$ upward. At smaller
levels Products (3) transports the already
defined column. Use **one** choice of the
signed right inverses and of all averaged
placement identities in Columns §1, Products
§2 and Reflection §5. This includes the
assignments of failed tests and incident
parents before substitution. It is part of
the definition of both sides of the reflected
form.

For Local §2 the one-occurrence bound of
Columns §2 can be restricted to orders
$4\le D'\le J_s$, $P'=D'-2$ and
$D'+1\le R'\le R_s$ on the marked input
and output. This assertion concerns its
numerical single-root estimates, without
requiring a new construction with vacuum
order $D'$. Indeed the anchor shift costs
at most degree $P'(R'+1)$ on the cover.
Use $P'$ differences at each flat end,
Taylor through the integral remainder at
$R'$ arguments and retain the factor
$L^{-R'}\le L^{-D'-1}$. The one-form
remainder costs $C_jL^{-1-P'}$ and the
slot remainder $C_jL^{-3k/2-P'}$ on $k$
slots. For zero slots the first differential
is zero after extracting the constant, so
the first remainder has at least one further
curvature factor $L^{-2}$. For one slot
it has a factor $L^{-3/2}$ and the slot
remainder requires a curvature. With two
or more slots the slot remainder already
costs $C_jL^{-D'-1}$ or less. This gives
the remainders needed for (2) of Columns.
All tests of the leading terms there use
degrees at most $D'-3$. The pre-ratio
bounds at a change of index are the ones
at output $J_s=j-1$ using the actual $j$
gauge and $j-1$ spin averages, with
$P'\le j-3$. On an unchanged step one
has $P'\le j-2$. The input always dominates
the smaller orders. Every additional
unmarked occurrence keeps the gain
$C_jL^{-j-2}$ of Columns §2 for the sum
with such an occurrence.

Thus for $D'=4$, $P'=2$, $R'=6$ the
respective one-child costs on two slots,
one slot with its curvature, three slots
and zero slots after the constant are
$$
             C_j L^{-3},\qquad C_j L^{-7/2},
             \qquad C_j L^{-9/2},\qquad C_j L^{-4}.
$$
The anchor degree is $14$. This reads the
same two moments and six derivatives at
each step with no decrease over the history.
Use Old variation for the references named
Variation in Passage and Local. The note
named Variation in Ordinary, Table and
Contacts of the joint schedule is the
new Variation listed above.

## 5. The measured factor and the reflected lists

For the higher moments in Fixed limit §3 use
Joint (4) and the bound following Joint (6),
in place of the reference to the last
paragraph of Sewing §4. In detail let $H$
be the product Haar measure of Sewing,
$\widehat Z$ its measured contact polynomial
and $l$ a fixed number of row labels. In the
coefficient $[\widehat Z]_l$ insert independent
vertex rotations at fixed bonds. Each tree
column $v_i$ of unit row norm has
$\|\|v_i\|\|_{L^q}\le C\sqrt q$ and the
sum of squares of its noise columns is
bounded by $(\sqrt3-1)^{-2}$ by Joint (4).
The tree block is the skew matrix of that
note on the direct sum of column spaces
after deleting the ordinary fine contact.
The Gram determinant bound and Hölder on
its $k$ rows give the $L^q$ bound
$(C\sqrt{q(1+k)})^k$ for its Pfaffian.
In the table the remaining entries on
the fixed profiles are bounded, and there
are no cross entries to the tree block.
Product Haar is invariant under these
rotations. Consequently for $2\le q<\infty$
$$
       \|[\widehat Z]_l\|_{L^q(H)}
                   \le C_{l,d}\,(1+q)^{l/2}.                       \tag{3}
$$
The empty block has coefficient one. A
bounded observation or another bounded
gauge average costs its supremum after
this estimate. A centered average of
variance at most $C_d u^4$ has integral
against that coefficient bounded by
$C_{l,d}u^2$ at $q=2$, before projection.
A change in a single shrinking tree
pairing uses its $L^2$ error times the
same estimate on the remaining rows.
These estimates prove the asserted
variation replacements without requiring
a pointwise bound uniform in the mesh.

Include in the selection of Fixed limit
§§1–2 also the actual reflected lists of
Grid halves (5)–(7). A list in one open
half uses its prescribed roots, including
the margin for the entire read, and the
other half the exact reflected roots,
path orders and rounding decisions.
In particular include the upper corners
on the reflected axis. The grid offsets
and the choices of axes add at most
countably many selection requirements.
Take the same finite bounds on fixed
geometries also for the images. Margins
can be restricted to reciprocal integers.
For a jointly observed pair of halves
the moving width divides $M_{0,N}$, so
the vertex grids agree on reflection.
At positive margin the two completed
regions are disjoint eventually. Their
measured Haar factors use disjoint
bonds and (3) applies on each side.
The within-half incidences, shrinking
ratios and reversal signs are those
proved in Grid halves §3. The measured
stencil means on the second half are
the conjugate ones. This supplies the
lists needed there on one sequence.
General coordinate offsets use Offsets
on its stated observational domain.
No assertion here permits an arbitrary
mixture of reflected and unreflected
forests on overlapping fine cells.

The final physical scalar is the one
in Translations (5)–(6). In particular
in a measured coefficient the correction
uses the **physical** microscopic
logarithm and the same multiplication
on each sublist of Sewing §4. It is
independent of the measured variables.
Use one retained start $t(N)$ even on
sublists without measurements. Fixed
limit identifies the physical marginal
with the start at $N$. The estimates above
do not identify a simultaneous microscopic
start on a measured list.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
