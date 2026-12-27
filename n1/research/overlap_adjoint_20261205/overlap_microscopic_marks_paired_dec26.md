# Absolute variation for separated microscopic current rows and arbitrary fixed slots

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§116.5 and 118, including Proposition 118.6 and
Lemma 118.7 on pp. 954–955, with the paired formulas and
the actual adjoint schedule below. Use the same hypotheses
on the integrations and the physical vacuum.

* [Variation (1), (7) and §§2–4](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Retained (1)–(2)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Square (1)–(3)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Sites §§1 and 5](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns (1)–(2)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Local §§2–4](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Products (1)–(7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Insertions (1)–(3)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Transport (1)–(5)](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Auxiliary (1)–(5)](overlap_microscopic_marks_auxiliary_dec26.md)
  **b2eb6e8d4745de6cc28f2c7686f3659e166df2ad**.
* [Line §§1–2](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Marked (4)–(7)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.

## 1. A bound before taking a gauge marginal

Keep the massless adjoint SU(2) Majorana overlap fit of
Variation. Spin is antiperiodic on all four axes, links
are periodic and the center background is trivial.
Use every original component and its undivided polynomial.
Fix the physical period $d$ and observing level $s$.
Write $a=a_N$, $M=M_{0,N}=a_0/a$, $y=x_N$ and use
the original gauge measure with the full auxiliary history
$d\mu$, divided throughout by the same vacuum $\mathcal Z$.

Take finitely many clover rows $u_i$ of Marked (5).
They have an original slot at each site. More generally
each row can be a sum over sites of the finitely many
stencils of Insertions (1), with arbitrary deterministic
coefficients in spin and plane, and bounded deterministic
profiles at the sites. Require that for every $\delta>0$
their numerical coefficients **including** $a^{1/2}/g$
are bounded by $C_\delta M^{-1/2+\delta}$, with $g$
the bare coupling. The clover itself is still inside
the integral. For the normalized curvature–gluino fields
this bound follows from Products (3), (6) on the physical
start, since $w=7/2$, and Step (3)–(4) for the stencil
units $1/(h_N t_N)$. In particular it holds for Line
and also for the unmodified smeared bare row in the units
of Insertions (1).

Assume different row labels have supports at mutual
periodic physical distance at least a fixed $\ell>0$.
For **one** row there is no such restriction. Use a
subset of the rows as centered insertions, and put
the others in a set $D$. For $i\in D$ take any entry
$$
                 e_i=(u_i^TC^{-1}B_s^T)_{k_i}
$$
with the charge matrix $C$ and actual auxiliary column
$B_s$ of Variation. The same entry may be chosen at
different labels. For the ordered list $I$ of the
centered rows include also a bounded number of unscaled
centered microscopic coordinates in arbitrary order.
Their sites are fixed for each term, with **no**
separation requirements. Write $T_{I,s}$ as in Retained,
including all exterior coefficients at $s$.

We prove for every $\delta>0$ that
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int
       \left(\prod_{\substack{i\in D\\\mathrm{rows}}}|e_i|\right)
           \|T_{I,s}\|\,d\mu
                    \le C_{d,s,\ell,\delta} M^{-|D|+\delta}.}       \tag{1}
$$
Here and below constants include the list bounds.
The estimate permits an arbitrary bounded measurable
multiplier on the entire gauge history. Its proof
does not replace a current by an absolute sum of
its site coefficients. No scalar subtraction is
made between different rows of (1).

## 2. Which squared coefficients have to be integrated

By the triangle inequality split each current into
its two chiralities, including the rows in $D$.
For $A$ a sublist of $I$ use the positive reading
$P_s(A)$ of Retained (1). Each chosen row $u^T$
is followed by $\overline{u}^T J_{\rm spin}$ of
the same chirality, with the indicated sign of
Square (1). These rows are evaluated at the
same links. The remaining output evaluation
sums over complete pairs with the fixed signs
of Retained, of norm $2^{3V_s}$ for
$V_s=(d/a_s)^4$ sites. This positivity needs
no rank condition on the overlap. Write $Y$
for the product of the absolute values in (1).
It suffices to prove
$$
 \begin{aligned}
 \mathcal Z^{-1}\int P_s(A)\,d\mu
                   &\le C_\delta M^\delta,\\
 \mathcal Z^{-1}\int Y^2 P_s(A)\,d\mu
                   &\le C_\delta M^{-2|D|+\delta}.                \tag{2}
 \end{aligned}
$$
Indeed Cauchy–Schwarz against each positive
$P_s(A)d\mu$ bounds its reading with $Y$ by
$C_\delta M^{-|D|+\delta}$. Retained (2) then
uses two such readings on complementary
sublists, with square root of their product.

In both integrals in (2) bound every assigned
coordinate pair by the sum over its three colors.
The omitted terms are nonnegative pointwise
even with the current pairs and output pairs
present by Square. Perform this step only on
the prescribed coordinates, leaving the currents
summed as rows. This gives the site singlets of
Sites §5. For the second integral each factor
$|e_i|^2$ is evaluated with **two distinct sets**
of external variables of Transport §1, one for
each copy, and fixed final entries. The second
copy uses the complex conjugate coefficients
and the same real $B_s$. One may give each of
the $2|D|$ factors its own set. In particular
no repeated output index can kill a square.
The degree-one site input for this representation
has one external slot with the clover coefficient
of $u_i^TC^{-1}$ or its conjugate. Component
extraction gives the stated product, with the
fixed reordering sign if the copies are odd.
Equivalently use one odd tag before each
external linear factor to make it even. There
is no Wick pairing between these variables.

Consequently (2) needs only the signed integrals
on the following labels before restoring the
output indices and complete pairs.

* A selected centered current gives **two**
  active labels, both of the same charge $+1$
  or both of the same charge $-1$ in Words (5).
  A singleton has no scalar by parity. The two
  labels together have charge two modulo four.
  The scalar there is zero by the charge rule
  of Insertions §2 and Variation §2.
* A factor $|e_i|^2$ gives two external labels
  on the same support. Their occurrences have
  no ordinary letters at the start. Positive
  external degree cannot give an extracted
  scalar at any step.
* Each prescribed coordinate pair gives one
  additional site label with a sum over color,
  called a fixed label below. It uses the original
  sign and order of Retained. We allow all
  possible scalar terms involving these labels.

An exponential in the distinct tags of the
active rows gives the required ordered product
on extraction, since their centered letters
anticommute. The fixed pairs have even degree.
We use the raw input rule of Marks §2 with
these actual factors and no higher entries
at the start. In particular the duplicated
row is **not** an independently sampled field.

## 3. Growth along the levels

Let $m_r=M_{0,r}$ and $H_r=M_{r,N}$, so $m_r H_r=M$.
On a connected coefficient at level $r$ let $q$ count
active and external labels together, and $p$ count just
external labels. Use the norms of Local §2 and Transport
§2 on the evaluated profiles. Include both kinds of
entries and the new extracted scalar, charging the
latter at the step of extraction only. When the list
has a fixed label sum over **all** anchors, otherwise
use the supremum per anchor. Use the following units:
$$
 R_r=
 \begin{cases}
     m_r^{-q/2} H_r^{-p}&\text{without fixed label},\\
     H_r^{-p}&\text{with a fixed label}.
 \end{cases}                                                       \tag{3}
$$
In particular the second unit can be used when all
the labels are fixed. We prove a bound $C_\delta M^\delta R_r$
for each of these costs for every $\delta>0$.

At $N$ the only initial entries are the individual
inputs. A current obeys the first bound by §1 and
the raw and failed stencil estimates of Marks §2.
This estimate applies also to its conjugate and to
a single external slot by Transport §3. Fixed pairs
have site cost at most $C h_N^2$ by Variation §2.
In the expansion at the first step the failed
stencils retain the original tests until their
gains are used. The numbers of occurrences per
site are bounded at this fixed degree. In particular
one can use the first-step bounds of Local §2
even charging a fixed power of $1+y$ there.

Use $L=L_{r+1}$ and $j=J_{r+1}$ on a step from $r+1$
to $r$. The linear map has the child factor $L^4$
only in the first norm in (3), by Marks §3.
When there is no fixed label and only one original
row support, the complete list of possibilities
and the corresponding powers before the factor
$C_j$ are
$$
 \begin{array}{c|c|c|c}
 (q,p)&\text{before child count}&
             \text{after count}& R_{r+1}/R_r\\\hline
 (1,0)& L^{-7/2}&L^{1/2}&L^{-1/2}\\
 (2,0)& L^{-3}&L&L^{-1}\\
 (1,1)& L^{-9/2}&L^{-1/2}&L^{1/2}\\
 (2,2)& L^{-5}&L^{-1}&L .
 \end{array}                                                       \tag{4}
$$
For the first two use Columns (2) as restricted
in Local §2, and the absence of an extracted
scalar in §2 above. For the third use the even
ordinary parity bound of Transport (2), since
ordinary parity stays even for a pure external
singleton. The fourth uses its two-slot estimate.
With a fixed label and $p\le2$, the bound
before any child count is $C_j L^{-3}$ at
$p=0$, $C_j L^{-4}$ at $p=1$ and $C_j L^{-5}$
at $p=2$, or better. Multiply by $L^p$ to
change units. The constant in these bounds is
allowed to depend on the prescribed order at
index $j$, as in Transport §2.

All other cases involve at least two distinct
original row supports. Every output entry then
contains the parents of their positions, including
the corresponding position records of an extracted
scalar. Indeed the starting positions follow
the supports through unions, also in the
restoration of exclusions, by Marks §§1–3
and Columns §3. Its physical diameter is bounded
by $C(1+n)b_r a_r$ at cover $n$, including the
displacement to each original descendant.
Thus $(1+n)b_r a_r\ge c\ell$. Spending one
extra unit of output exponent bounds the
unweighted loss relative to the larger reserve by
$$
              C\exp(-c_\ell m_r^{19/20})
                        \le C_{\ell,k} m_r^{-k}                     \tag{5}
$$
for every fixed $k>0$, using $b_r a_r\le C m_r^{-19/20}$
from Columns §3. This estimate is for periodic
distance and also applies to long supports.
It only needs the row positions, regardless of
the positions of the fixed labels. In particular
it works when $p>2$ in the second norm.
Use the linear estimate with that spare
output exponent on the **same step**. All
powers of $L$ here including the child count
and $R_{r+1}/R_r$, and all fixed powers of
the scale polynomials, grow more slowly
than every $m_r^\eta$ as $r\to\infty$ by
Step (3)–(4). Thus the linear bound in
the remaining cases, in units (3), is at
most one at sufficiently high levels.

For each fixed $\eta>0$ the product of
the linear factors in these units on any
interval is at most $C_\eta M^\eta$.
In fact at the steps of (4) the powers
in the last two columns cancel. Use Common §1 and
Step §1, requiring $C_j\le L(j)^{1/j}$
for the corresponding finite lists at
each index. It suffices that the ratio
of the logarithms tend to zero. This is an explicit finite pre-ratio
requirement imposed together with Columns (10)
and Transport §2 when the common schedule
is chosen. All lists subsequently use that
one schedule. At any fixed order only a fixed
initial segment has $1/j>\eta$ or has
insufficient index. The constants at
those levels give a finite product
independent of the upper endpoint.
The larger reserve in (5) is requested
at output with the ordinary input exponent
two, so there is no accumulation of
reserve requirements.

For two or more nonempty parts use
Products (7) and Transport (3). In
the presence of a fixed label root at
its part, summing that cost over anchors
and bounding each other part per anchor
by its own cost. This is the distinguished
version in Marks §3, also used in Local §4.
The product of the units at $r+1$ is at
most the unit for the full set at $r+1$,
since external counts add, and on joining
a fixed label the extra $m_{r+1}^{-q'/2}$
from any part without a fixed label
is at most one. Changing to the unit at
$r$ costs at most $L^p$. Together with
the one-step factors this costs at most
$C_\eta M^\eta$ for every $\eta>0$.

To sum these estimates, iterate the
recursion on a fixed coefficient, keeping
each maximal linear interval together.
A tree on $k$ initial labels has at most
$k-1$ nonlinear vertices and at most $2k-1$
such intervals including the top one.
The step choices cost at most
$(1+\log M/\log 3)^{k-1}$ per shape.
There are finitely many labeled shapes.
The initial costs, linear interval bounds,
one-step nonlinear factors and step count
therefore fit $C_\delta M^\delta$ in the
claimed units by using $\eta$ sufficiently
small in the finite number of factors.
The same calculation includes a scalar
recorded at the last vertex or on the
last linear step.

## 4. Restoration

All extracted scalars have $p=0$. Those with a fixed
label have a summed bound at each step by §3.
With no fixed label they either vanish by §2 or
carry at least two separated row supports. In the
latter case use a further spare output cover unit
in (5) at extraction to sum over at most
$V_r=(d/a_0)^4 m_r^4$ roots. The step count for
these scalar sums costs at most $1+\log M/\log 3$.
Thus each accumulated scalar is bounded by
$C_\delta M^\delta$ for every $\delta>0$. No
unrestricted sum of single-current absolute
values has been used.

At $s$ the remaining anchor counts and output
dimensions are fixed. In each surviving term
of the exponential and packing, (3) supplies
$H_s^{-p}$ for the part of external degree $p$.
The total of these degrees in the second integral
of (2) is $2|D|$, so the total factor is
$H_s^{-2|D|}=m_s^{2|D|}M^{-2|D|}$. Sum the
unmarked absolute majorant after extracting
the common scalar, with the original lower
bound on the vacuum, exactly as in Variation
§4 and Limits (1). The marked bounds use all
original assignments before dropping exclusions
in the positive majorant. The remaining operations
are the fixed output evaluations of §2 and a
finite partition sum. Using smaller losses on
their parts proves (2), hence (1).

One may use $B_l$ at any fixed $l\le s$ in the
external entries by keeping all entries at $s$
and composing with the actual remaining columns.
They have bounded norms by Variation (7).
No row in (1) can be identified with a measured
ternary path using this argument.

For overlapping **different** current labels,
the assigned sublist in Retained (1) can
contain two current pairs. The four charges
then sum to zero modulo four. A possible
scalar has per-root size in units $m_r^{-2}$.
Its sum over $V_r$ sites loses $m_r^2$ and
(5) is unavailable. Thus this proof does not
apply (1) to that case, even if the original
two-label observable has a scalar subtraction.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
