# Ordered overlap factors in several measured positions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E12.2 and E15.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **05d44bae3f5a69b2f9335e4cf329d3b3e867aebf**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Chain (2)–(4)](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Spin history §§1–3](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Step (1)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Fixed marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Hybrid (2) and §2](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Transport (1)–(5)](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Products (2)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Translations (5)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Limits (1), (8), §§2–4](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Graph (1)–(3)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Weak graph §§2–3](overlap_variation_graph_dec27.md)
  **ae47b6bfaefde288240025c3576c762f8f9ab318**.
* [Breaking (1), Lemma 1](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Columns §§1–3](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Spin (1)–(9)](overlap_variation_spin_dec27.md)
  **be65098bb0d708f185babdffaf05aed11c0ffb77**.
* [Zero (1)–(6)](overlap_variation_zero_dec27.md)
  **c9fda7d43d537854df5cdb593d15ebebfc653c5a**.
* [Deletion (1)–(9)](overlap_variation_deletion_dec27.md)
  **9d55ce21d0122ce06d91e4024b8cc3c24b1a2f38**.
* [Hits (1)–(8)](overlap_marginal_hits_dec27.md)
  **040b0ea1ceb9c61557941c00b36f3505e49a0d6d**.
* [Positions (1)–(8)](overlap_spin_products_dec27.md)
  **9adcef2af5a04e3fa84145629038c9906ec5acfa**.

## 1. The multi-position reduction

Let $I$ be the list of Hits §1, $3\le\Delta_i\le4$.
In derivative coordinates use the same convention for the
profiles as there. Write $I_4$ for its even labels of weight
four, $f_J=\prod_{i\in J} f_i$. Use the centered measurement
of Positions, with $k$ of its positions specified. In the
ordered coefficient replace the row at each such position
$q$ by the corresponding coordinate of
$$
 \begin{aligned}
  B_s W_{q,N}X,\qquad
  W_{q,N} &= u_{q,0,N}(1-D)u_{q,1,N}
               \cdots (1-D)u_{q,b_q,N}.                            \tag{1}
 \end{aligned}
$$
Here $b_q\ge0$ is fixed, $D$ is the microscopic half-overlap,
and $u_{q,h,N}$ is sampled multiplication by a smooth
periodic spin matrix $u_{q,h}$, scalar on color. Set
$\mathbf u_q=(u_{q,h})_{h=0}^{b_q}$. Use identical draws,
waves and fields in all positions. Write $H_N(\mathbf W;I)$
for the measure of this word including the full physical
product. Use $P_N((v_q)_q;I)$ for the coefficient with the
same positions replaced just by $B_s v_{q,N} X$.

**Theorem.** There are numerical multilinear maps
$R_{b,d,N}[J]$ on $b+1$ spin matrices for every list $J$
of weight-four coordinates. They depend on those coordinates
and the fixed prescription, independently of the profiles,
measurement, observing level, other positions and complementary
fields. Suppress $d,N$ in $R$. At fixed $s,d$,
$$
 \begin{aligned}
 H_N(\mathbf W;I)
   &=\sum_{\substack{J_q\subseteq I_4\\
                       J_q\ \mathrm{pairwise\ disjoint}}}
       P_N\!\left(
            \big(f_{J_q}R_{b_q}[J_q](\mathbf u_q)\big)_q\,
                       \mathrel{;} I\setminus\bigcup_qJ_q\right)+E_N,\\
 \|E_N\|_{\rm TV}
   &\le C_{s,d,I,\mathbf b}
         M_{0,N}^{-1/3}\prod_{q,h}\|u_{q,h}\|_{C^1}.                \tag{2}
 \end{aligned}
$$
Use fixed bounds on the physical profiles, the variation
norm of Hits and $M_{l,t}=a_l/a_t$. The graph may be retained.
All evaluations in the sum are pointwise at a single argument
**per position**. Joint tests use exactly these diagonal
restrictions. The maps have bounds
$$
 \begin{aligned}
   \|R_b[J]\| &\le C_{\epsilon,d,b,J}M_{0,N}^{\epsilon}
                                                 \quad(\epsilon>0),\\
   \|R_b[\varnothing]-\Pi_b\|
      &\le C_{d,b}\big(e^{-c_b b_N}+L_N^{-3/4}\big),\\
   \Pi_b(m_0,\ldots,m_b)&=m_0\cdots m_b,                           \tag{3}
 \end{aligned}
$$
where $b_N$ in the exponential denotes the cover parameter
of Zero §4, and $L_N=a_{N-1}/a_N$. In particular,
$$
   R_0[J](m)=\mathbf1_{\{J=\varnothing\}}m,\qquad
   R_1[J](1,m)=m_{d,N}(J)(m)                                      \tag{4}
$$
in the notation of Hits (8). The estimate for the empty
list is on the **whole** matrix at one position. It need not
be applied to each factor separately.

For $I_4=\varnothing$ it follows that the original ordered
strings have exactly the two limits of the ordinary products
$\Pi_{b_q}(\mathbf u_q)$ in their respective positions.
This uses multilinearity and the fixed-cutoff bounds in
Positions, then the local period result there. For general
$I_4$ we give the reduction with the **actual** maps, which
can later be combined with growing coefficients. No convergence
of the individual nonempty maps is assumed or inferred.

## 2. Microscopic start and the numerical maps

We first reduce just one of the rows. Expand its $b$ factors by
selecting the subset $T$ at which to use $-D$. The empty subset
already gives $\Pi_b$. Fix $T\ne\varnothing$, temporarily
omit its sign, and anchor at the rightmost site, that of
the ordinary $X$. At the leftmost site put one passive end.
Give every intervening spin matrix a constant value $m_h$.
Keep their order even if two successive multiplications act
at the same site.

The resulting raw column obeys the two starting estimates
of Deletion (3) in the product of the matrix norms. Here is
the check for more than one $D$. For the ordered chain of
$|T|$ entries use the blocks of Breaking Lemma 1 as in
Zero §4. Sum the relative displacements and inspections
one kernel at a time, using the end of one as the anchor
of the next. There is a single free root. With $n_j$ the
block lengths of the respective entries and
$n=|T|+\sum_j n_j$, the product has the same exponential
summability in $n$, with constants allowed to depend on $b$.
Indeed the extra choices of the $n_j$ at given sum grow
only polynomially. The joined support is connected along
these endpoints. The two moments, fixed powers for the
endpoint balls and all allocations of the six normalized
derivatives cost at most a fixed polynomial in $1+n$ and
the cover cost $e^{C_b n/b_N}$ of Zero §4. The one ordinary
slot cancels the divisor $h_N$ in the divided norm. One
may decrease the exponential rate to pay these costs, for
all sufficiently late $N$. This argument uses the grouped
kernels of Breaking before summing over blocks.

At flat links on the infinite lift the full column sum is
the ordered product with every $D$ replaced by
$\widehat D(0)=0$. Absolute summability just proved allows
the successive sums, without commuting any spin matrix
through a kernel. The terms with $n\le c b_N$ all fit
inside one short ball for small fixed $c>0$. The rest
and their possible short readings have divided cost at
most $C_b e^{-c_b b_N}$. Therefore the actual short
reading of the whole column has this bound. The lift is
only used in the comparison. Every term on the torus
keeps its original signs and failure corrections.

When the matrices are functions, first replace them on
this chain by their values at the root of $X$. The telescoped
difference in them has an extra factor $C_b(1+n)a_N$ on
the $C^1$ unit balls, by the joined diameter in microscopic
units. The same estimate applies to the six derivatives
in the links, which act on the kernels only. Any fixed
block length factor at this start can also be paid by a
scale polynomial of Step (4). In particular this initial
error has ordinary cost $C_\epsilon M_{0,N}^{-1+\epsilon}$
after restoring $h_N$. The bound holds across the seams
by periodicity. For $T=\varnothing$ no freezing is needed.

For the frozen column on $T\ne\varnothing$ run exactly
Hits (2) on the weight-four coordinates with constant
profiles, starting at this new raw column in empty physical
degree. Use $\eta_{l,T}^J$ for the reading at each split,
multilinear in the $m_h$. The two signed lists use the
same regular and packed entries and negative raw subtraction
as in that recursion. Translation by a parent spacing and
color invariance apply to the joined column, with the two
external spin signs on a joint circuit. Thus the readings
are independent of the root in its local frame. Define
$$
 R_b[J]=\mathbf1_{\{J=\varnothing\}}\Pi_b+
        \sum_{\varnothing\ne T\subseteq\{1,\ldots,b\}}
            (-1)^{|T|}\sum_{l=0}^N\eta_{l,T}^J .                   \tag{5}
$$
This gives (4) directly. With $G_{l,T}^J$ the residual
after that split, the preceding starting bounds and
Hits §3 give
$$
  \|\eta_{l,T}^J\|+\|G_{l,T}^J\|_*
    \le C_{\epsilon,b,d,J} M_{0,N}^{\epsilon} M_{l,N}^{-3/4}.
                                                                    \tag{6}
$$
Indeed every linear step acts on a zero reading and costs
$C_j/L$ after the child sum. A hit with the physical
inputs is still Hybrid (2) with Transport (3), with at
most $|J|$ such steps. The chain occurs only at the initial
level. There is no change to the two lists thereafter.
For the empty sublist omit $M_{0,N}^\epsilon$ by Deletion
(5) and keep the exponential bound on $\eta_{N,T}^\varnothing$.
For $l<N$ one has $M_{l,N}\ge3^{N-1-l}L_N$. Summing gives
(3), including its sharper empty estimate.

## 3. Reducing one row with the others still present

Fix the distinguished row $q$. Implement each other specified
row by an independent passive copy at the microscopic start,
with the whole kernel of (1) and one ordinary letter as in
Positions §1. Call these the remaining rows. This convention
also works with $b_{q'}=0$, which will be useful when we
repeat the argument. On restoring, keep one fixed coordinate
from each copy in the given order. All the following estimates
are first on the graph-free marginal, with $C^1$ unit costs.

### 3.1. Coarse bound without reduction

Any connected array carrying at least one remaining row,
arbitrary other remaining rows and a physical sublist,
has ordinary per-root cost at any level $l\ge s$ at most
$C_\epsilon M_{0,N}^{\epsilon}$. Indeed the start costs
$C h_N$ per row by §2, including for the empty selection
$T$. Each passive degree is retained. Thus on every
linear segment we may use Transport (2) after child sums,
at cost $C_j$ per step. Use (3) of Transport and Hybrid (2)
on every merger or new physical hit, keeping the ordinary
letters on their original lists. The other physical inputs
have dimensions at most four, hence cost at most an arbitrarily
small power at their levels by Products (6). There are at most
$k-1+|I|$ mergers and hits in a tree. Their placements,
the bounded number of linear segments with Spin (8) and
the scale polynomials of those steps together have arbitrarily
small power cost by Step (3)–(4), as in Positions §2.

The same bound applies if we include the distinguished row
without reduction. It retains any additional small scalar
factor in the starting estimates, in particular the initial
freezing gain of §2. If a distinguished row is instead
introduced by one difference at level $t$ in Positions (4),
with smooth matrix $g$, then the resulting marginal costs
at most
$$
 C_{\epsilon,s,d} M_{0,N}^{\epsilon}M_{0,t}^{-1}
                                  \|\nabla g\|_\infty .             \tag{7}
$$
Use the additional displacement factor on its birth step,
including when the letter has a hit there. For this and the
following marginal estimates apply the connected bounds on
each part containing a passive slot, the ordinary bounds
at $s$ on the other parts and the **combined** numerical
bounds of Products §4 and Translations. The number of slots,
site count at $s$ and terminal conversion are fixed here.

### 3.2. Meeting a remaining row

Run the signed recursion of §2 just on the single distinguished
row, at the actual profiles frozen at each root as in Hits §4.
Track the residual containing this row. Until it meets a
remaining row in a connected coefficient, the recursion
on it is unchanged. This follows by selecting degree zero
in all remaining passive copies on this component. Its
ordinary inputs other than the distinguished occurrence
use exactly the original prescription on their own labels.

Suppose the residual first meets a part with at least one
remaining row on $l\to l-1$. Stop splitting and carry the
entire connected term as an error. At the meeting use (6),
the bound in §3.1 on the other parts, Hybrid (2), and Transport
(3). Undo the division by $h_l$ as in Hits (5). At the output
the cost is at most
$C_\epsilon M_{0,N}^\epsilon M_{l,N}^{-3/4}$.
From now on there are at least **two passive slots in the
same component**. These degrees add, even on a complete
matching of the ordinary letters. No scalar extraction can
separate the slots. On subsequent linear steps Transport
(2) now supplies $C_j/L$ after summing the children.
Every subsequent nonlinear meeting consumes another
component or new labels, with arbitrary small power cost as
in §3.1. The lost inverse ratios at all such meetings,
including $L_l$, form a fixed length product, absorbed by
Step (3)–(4). The bound at $s$ for this first meeting is
therefore
$$
 C_{\epsilon,s,d} M_{0,N}^{\epsilon}
                  M_{l,N}^{-3/4} M_{0,l}^{-1}.                    \tag{8}
$$
Here $M_{0,s}$ has been included in the constant. Summing
over the meeting levels costs at most
$C'_{\epsilon,s,d} M_{0,N}^{-3/4+\epsilon}$, by summing
$M_{0,l}^{-1/4}$. The proof includes meetings at the
microscopic start and at the last step before $s$.

### 3.3. Other errors and the full positive term

Before such a meeting use Hits §4 at each step. A first
hit with any label below weight four gives the gain
$M_{0,l}^{-1/2}$ there. For each error in freezing the
physical profiles or the matrices, the corresponding
gain is $M_{0,l}^{-1}$ up to a scale polynomial by Hits
(4). The varying matrix product in (6) costs only one
first derivative on a single argument at a time. Hence
the sum of these errors costs
$C_{\epsilon,s,d} M_{0,N}^{-1/2+\epsilon}$ by Hits (6).
They can be propagated with the remaining rows using §3.1,
since at least one passive slot is present. No division
or zero reading is needed after declaring an error. The
initial error of §2 is smaller. The unsplit residual at
$s$ costs at most $C_{\epsilon,s,d} M_{0,N}^{-3/4+\epsilon}$
by (6).

It remains to identify the positive raw term at every
split. For a sublist $J$ on the distinguished row this is
the **entire** original coefficient on $I\setminus J$
with all remaining rows unchanged, and with the distinguished
row replaced by
$$
 B_{s,l} \left(f_J\eta_{l,T}^J(\mathbf u_q)\right)_l B_l X .          \tag{9}
$$
To see this take the coefficient of degree one in the
distinguished passive copy, leaving the entire exterior
algebra of the other copies in the background. The
incoming list at degree zero in the distinguished copy
is the full one on the other inputs. At degree one the
continuation to the terminal read is linear in the new
entry. The split adds a raw site letter acting on that
whole degree-zero ket and subtracts the same raw site
letter on the negative list of the residual. This is
exactly the two-list identity of Deletion §3, with all
other sources still present. Extracting a monomial on $J$
on this entry leaves only complementary labels on the
background, including all their lower coefficients and
scalar terms. Moving the consumed tags past it has
positive sign since they are even. The site sum and
Chain (2) now give (9), with source order restored as
in Positions §1. In particular all subsequent contacts
of the positive letter, including those with the remaining
rows, are in (9). Estimate (8) was for the residual,
which includes the **negative** letter.

Telescope (9) from $l$ to $N$ as in Positions (4).
By (7) at each difference and (6), the sum of these
errors over $l\ge s$ is bounded by
$$
 C_{\epsilon,s,d}M_{0,N}^\epsilon
       \sum_{l=s}^N M_{l,N}^{-3/4} M_{0,l}^{-1}
       \le C'_{\epsilon,s,d} M_{0,N}^{-3/4+\epsilon}.              \tag{10}
$$
Here the geometric sum in $t\ge l$ has already been taken.
The extra terms with $l<s$ for (5) have the same bound by
(6) and §3.1. Thus after summing the signs of the selected
$T$, we have reduced **one** position to the stated spin
changes on its incident sublists. The error is at most
$C_{\epsilon,s,d} M_{0,N}^{-1/2+\epsilon}$ for every small
positive $\epsilon$ on the fixed unit balls.

## 4. Iteration, profiles and graph

Do this successively at all specified positions, leaving
each already reduced row in the background as a row with
$b=0$. At each stage the $C^1$ costs of the new spin
matrices are bounded by any prescribed small power of
$M_{0,N}$ times fixed profile norms by (3), since the
maps are independent of position. The sublist choices
are disjoint and every such ordered family occurs once.
The number of stages and of terms is fixed. Taking the
total loss at most $1/6$ proves (2) on the marginal, with
the matrix costs reinstated by multilinearity. Joint smooth
tests follow by the absolutely summable expansion of Limits
§4, with a fixed number of derivatives sufficient for the
tensor bounds. On these tests a diagonal identifies all
the matrix arguments of a string and the physical arguments
it consumes. There is no restriction between different
positions.

For the stabilized graph apply Weak graph §§2–3 first
to the **unsplit** words. There are at most $\sum_q b_q$
extra kernel entries after expansion of (1), with all
intermediate sites summed. Each such site sum adds only
a polynomial in $a_N^{-1}$ at fixed period. Truncate each
full kernel as in Weak graph (3), choosing the common
logarithmic length after increasing this polynomial and
the requested error power. A telescoping difference keeps
the other kernels bounded. This uses a fixed number of
additional excluded windows in the graph proof. Each
summed chain transforms at its endpoints, so the rotations
on the exact sums and the shared Haar image there are
unchanged. On the reduced words use Positions §2 and (3)
above. Arbitrarily small power growth on a fixed number of
maps preserves the arbitrary positive power error of this
comparison. Tensoring the marginal with the single common
Haar image retains its variation bound. This proves (2).

This is a statement on the specified measured coefficients.
It provides no independent renormalization of the gauge
equation or of an arbitrary physical list of higher weight.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
