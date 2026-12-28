# Several local spin changes on one centered measurement

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E12.2 and E15.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **0cffba9703174ab703d84e3cb8db19e81054541a**.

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
* [Spin history §1](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Step (1)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Fixed marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Hybrid (2) and §2](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Transport (1)–(5)](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Auxiliary §§2–4](overlap_microscopic_marks_auxiliary_dec26.md)
  **b2eb6e8d4745de6cc28f2c7686f3659e166df2ad**.
* [Products (3)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Translations (5)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Limits (1), (8), §§2–4](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Graph (1)–(3)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Weak graph §2](overlap_variation_graph_dec27.md)
  **ae47b6bfaefde288240025c3576c762f8f9ab318**.
* [Breaking (1)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Spin (1)–(9)](overlap_variation_spin_dec27.md)
  **be65098bb0d708f185babdffaf05aed11c0ffb77**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Reflection (13)–(14) and §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Measured volume §§1–3](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Period (1)–(5)](overlap_variation_spin_volume_dec27.md)
  **d74a183219329118aa63866e0ec8a220aae32de9**.

## 1. Finite products of changes at specified positions

Use the common fit and products in these inputs. A measured
word is ordered. At level $s$ each position is a row of the
centered auxiliary field $B_sX$, where the microscopic
letter is $X=\lambda+\chi$ and $B_s=B_{s,N}$, with the original signs,
waves and shared draws. Their order and the order of all
physical labels are fixed. Smaller observation levels are
included by the common substitutions through $s$.

Choose any $k$ **distinct positions** in this word. At position
$i$ in this list make the change
$$
                    B_s X\longmapsto B_s g_{i,N} X                 \tag{1}
$$
in the required coordinate. Here $g_i$ is any smooth periodic
matrix on spin, scalar on color. The subscript denotes evaluation
on the corresponding grid. There is no requirement that the
coordinates at the chosen positions be distinct. We identify
them only after making their respective changes. Take the entire
centered coefficient of this word with a fixed list $I$ of
physical insertions as in Spin, including the product corrections.
Assume
$$
                  \sigma=\sum_{a\in I}(\Delta_a-4)_+<1.            \tag{2}
$$
No separation between any of the profiles is needed.

**Theorem 1.** The result has a limit in the variation norm
of Spin at fixed $d,s$, including the stabilized shared graph,
and a subsequent limit on the local tests of Measured volume.
This local assertion concerns the specified auxiliary word
and physical list, with the stabilized graph allowed. There
are no extra noisy fermion insertions. Use smooth profiles
in one fixed enclosing cell, or constant spin matrices. One may tensor the
profiles and take smooth joint tests with the given transitions.
All limits use the original selection. For any fixed
$0<\delta<1-\sigma$, replacing all changes by the ones at a
common level $n\ge s$ before taking limits costs at most
$$
              C M_{0,n}^{-\delta}\prod_{i=1}^k\|g_i\|_{C^1} .       \tag{3}
$$
This bound holds for $N\ge n$ on the graph-free marginal with
a constant depending on $s,d,I,k$ and the fixed test bounds.
After the cutoff limit it holds for the local reads with a
constant independent of large selected $d$, times the local
reference norm of the ordered coefficients before any exterior
identifications, defined in §3. The change at
level $n$ means the row $B_{s,n}g_{i,n}B_n$. The error estimate
uses the same level for comparison only at the end.

### Exact expansion

Put $M_{l,t}=a_l/a_t$ and $S_{t+1}=B_{t,t+1}$, with its
wave. Independently at each chosen position use
$$
 \begin{aligned}
   B_s g_{i,N}
      &=g_{i,s}B_s+\sum_{t=s}^{N-1}U_{i,t},\\
   U_{i,t}
      &= B_{s,t}(S_{t+1}g_{i,t+1}-g_{i,t} S_{t+1})B_{t+1}.        \tag{4}
 \end{aligned}
$$
At fixed links and draws this telescopes exactly. It uses
one row in each position. Each $g_{i,s}$ can be included in
the read at $s$, at a bounded cost. Let $K$ be the subset of
positions receiving differences, with indices $(t_i)_{i\in K}$.
Neither the $t_i$ nor the grid sites at birth have to differ.
Write $H_N(K,\mathbf t)$ for this coefficient, leaving the
unchanged rows implicit. The initial terms on the complement
of $K$ will be treated as part of the read. If $K$ is empty
use Limits directly.

Generate the changed positions by $|K|$ labeled passive copies
of the exterior source. In copy $i$ use one letter with the
additional column of Spin (5) at $t_i+1\to t_i$. Use the
original columns for the remaining transfers of that copy.
Extract degree one in each designated copy and take the
ordered output coordinates. This permits summing in the
coefficient norm before specifying any open indices at $s$.
One way to check the rule is to attach an independent odd
variable on the right of each designated letter. The exponential
of their sum is the product of their exponentials, since the
terms have even total parity. The coefficient of the ordered
variables, with the usual source-to-word sign, has the letters
in exactly the original positions. At a common step extract
the whole coefficient on the incoming ket. The ordinary letters
have all mutual and other contractions, even at that step.
No passive variable contracts. These statements also follow
by composing the linear source substitutions of Chain (2).
They do not require an inverse of the microscopic Dirac operator.

## 2. Estimates for a prescribed set of levels

For nonempty $K$ we prove, for every sufficiently small $\epsilon>0$,
$$
  \|H_N(K,\mathbf t)\|_{\rm TV}
    \le C_{\epsilon,s,d,I,k}
        \prod_{i\in K}
          \big(M_{0,t_i}^{-1+\sigma+\epsilon}\|\nabla g_i\|_\infty\big)
        \prod_{i\notin K}\|g_i\|_\infty .                          \tag{5}
$$
Use the marginal here. The length of the original measured
word is fixed. Normalize the nonzero Lipschitz bounds to one.
If any of them is zero on $K$, (4) vanishes.

Work with a connected array carrying a nonempty subset $U$ of
the new positions and physical sublist $J$, at output level
$l\le \min_{i\in U}t_i$. Before restoration its per-root
bound, including the absolute passive sums, is
$$
 C_{\epsilon,I,k}
  M_{0,\max_{i\in U}t_i}^{\sigma(J)}
            \prod_{i\in U}M_{0,t_i}^{-1+\epsilon},
 \qquad \sigma(J)=\sum_{a\in J}(\Delta_a-4)_+ .                    \tag{6}
$$
The constants in this estimate use the same fixed-order
reserves as Spin (7) and Period (2). Here and below a fixed
number of initial steps can use their own constants.
We give the argument because multiplying single-replacement
expectations would miss terms.

* A new position $i$ costs a scale polynomial times $a_{t_i}$
  by Spin §§2–3. This estimate is pointwise on the column
  before applying the integration. It follows from the
  displacement of each path, with the actual spin sign at
  a seam. The same factor multiplies each of its six
  normalized derivative bounds. For several new positions
  on the step use the raw list with a separate linear source
  for each. On a connected term the absolute path sums,
  with their inspections, multiply. The fixed number of new
  letters and all partitions of their hits cost a fixed
  power of the step polynomial by Fixed marks §§2–3, Hybrid
  (2) and Transport §3. Use the raw-letter estimate before
  cancellation, with the actual forced event on a failed
  entry. The passive slots have weight one. In particular
  the gain is one factor $a_{t_i}$ **per position** even
  on a single connected output.
* Between these births and hits the linear costs with
  passive degree at least one are bounded by $C_j$ per
  step including the children, by Transport (2). With
  two or more passive slots one even has $C_j/L$.
  There is no numerical extraction with positive passive
  degree. Each ordinary input attached at a hit costs (6)
  of Spin on its own disjoint physical labels. Its scale
  is at most $\max_{i\in U}t_i+1$. The extra one-step ratio
  costs a scale polynomial. Thus the positive exponents add
  to at most $\sigma(J)$ at the largest indicated level.
* To count the remaining costs, trace only components
  containing new positions after their births. A meeting
  of two or more such components reduces their number
  by at least one. A step involving further purely
  physical inputs consumes at least one fresh label.
  Apart from the births there are at most $|U|-1+|J|$
  such steps, with at most a fixed number of set partitions
  at each. There are at most $C_{I,k}(2+\max t_i)^{C_{I,k}}$
  placements. On each of the bounded number of linear
  segments use Spin (8). The product of the placement count,
  these losses and the bounded number of scale polynomials
  is at most $C_\epsilon M_{0,\max t_i}^{\epsilon}$, using
  smaller individual losses, Step (3)–(4) and $M_{0,t}\ge3^t$.
  This is bounded by $C_\epsilon\prod_{i\in U}M_{0,t_i}^\epsilon$.
  An output cover reserve at one prescribed step costs
  another scale polynomial as in Period §2.1.

This proves (6). In the product at $s$, the passive subsets
partition $K$. Apply (6) to each and use $\sigma(J)\le\sigma$
and $M_{0,t}\ge1$. All other factors have the ordinary bounds
at $s$ or the **combined** numerical bounds of Products and
Translations. The exterior projection at $s$ costs a fixed
constant. This proves (5). The proof also gives (6) with no
volume dependence beyond the per-root hypotheses in Period,
since it has not used the site count at $s$.

For fixed $K,\mathbf t$ the entire term is a measurement at
$1+\max t_i$, with bounded substitutions on its subsequent
history. Limits §§2–4 give convergence in variation. The same
argument treats the initial term at $s$. Set
$\gamma=1-\sigma-\epsilon>\delta$. Summing (5) with some
$t_i\ge n$ costs at most a fixed multiple of
$M_{0,n}^{-\gamma}$, by the geometric series on every
index. This gives (3) on the marginal and permits passage
through the series at fixed $d$. The original changes (1)
are bounded site matrices on a fixed number of fine slots.
The graph comparison of Spin §5 applies with the product
of their suprema, since the endpoints, first-step windows
and number of positions are unchanged. Its arbitrary spacing
power error restores a **single** product-Haar graph with
the limiting marginal. One can equivalently restore the
graph on a fixed intermediate observation before sending
its level to infinity.

## 3. A common estimate for the period limit

Choose $\delta'$ strictly between $\delta$ and $1-\sigma$.
For $K\ne\varnothing$, divide by the nonzero Lipschitz costs
on $K$ and the nonzero supremum costs off $K$. Multiply
each difference by $M_{0,t_i}^{\delta'}$. We claim the local
pairing of this scaled coefficient after the cutoff limit
is bounded by $C\|Y\|_{L^1}$, uniformly in **all** $t_i$
and all large selected periods. For this statement set
$$
 \|Y\|_{L^1}=\int\sum_{\mathbf a}|Y_{\mathbf a}(\omega)|
                                                    \,d\lambda(\omega),
$$
where $\lambda$ is the local reference probability of
Period §1 on the original arguments. The coefficients are
those of the given ordered expansion on coordinate tuples
$\mathbf a$, **before** any exterior multiplication or
identification of positions. A coordinate word has unit
cost even when a coordinate repeats. In particular the
unchanged exterior polynomial may be zero and this norm
positive. The conversion uses only a fixed level on a
fixed region. For a given tuple the actual exterior operator
after transferring the specified rows is bounded by the
sum of its absolute coefficients, which is the estimate
used in the restoration below.

Choose the margins of Period §2 for all the profiles, original
columns and reads through $s$ together. The union of all
backward neighborhoods for any choice of the levels fits in
this same enlargement by Reflection §5. Constant matrices
need no enlargement. In any reflected cell place the **whole**
scaled observation at $1+\max t_i$, with all the intervening
substitutions. The reflected signs and order are those of that
observation. The profile costs change by at most fixed factors.
Keep parity homogeneous and average over color on the whole
observable when required. This is possible since every $g_i$
is a color scalar.

Use $|K|$ passive copies in the filled volume, the same copies
for every cell. Add one even square-zero mark for each
$(\text{cell},i)$ with $i\in K$. Include that mark on the
birth in copy $i$ from that cell. Keep only roots in the
backward neighborhood of the corresponding reads, including
all their inspections, as in Period §2. Each output for the
chosen position takes its coordinate from that copy.
A different cell cannot supply that position, by the margin.
Within a cell there is just one such output per copy, also
when the spatial arguments of several copies agree. Hence
the prescribed coefficient gives exactly the required filled
product. In particular there is no factorial or cancellation
arising from permutations of cells. The signs from ordering
the different exterior factors are the ones in §1 applied to
the filled word, including the reversal under reflection.

Here are the changes to the uniform filling estimate.

1. On sets in one cell use (6) with the scaling. With
   $\beta=1-\delta'-\sigma-\epsilon>0$ the bound for a
   nonempty passive subset $U$ is at most
   $C\prod_{i\in U}M_{0,t_i}^{-\beta}\le C M_{0,l}^{-\beta}$.
   This uses $l\le\min_{i\in U}t_i$ and includes one output
   reserve. A raw mark on its birth step has the scaled
   one-root bound $C_\epsilon M_{0,t_i}^{-1+\delta'+\epsilon}$.
   The same loss with a slightly smaller exponent allows
   $l=t_i+1$ on this raw input. Use $p=|I|+|K|$ in the
   radii of Limits (2), with
   $0<\theta<\min(1/(40p),\beta/4)$. The ordinary terms
   without passive degree are unchanged. Every new mark
   also forces a read in its own cell. Thus the spare cover
   sums and radii of Period §2.1 give
   $g_l\le C r_* M_{0,l}^{-2\theta}$.
2. There are at most $pm$ labels and $|K|m$ passive slots
   on a set meeting $m\ge2$ cells. The traversal cover is
   still at least $c_0(m-1)M_{0,l}^{19/20}$. Include all
   birth halos, at whichever of the prescribed levels
   they occur. At a step with several kinds of new marks
   use the raw inputs of Hybrid §2 simultaneously with
   the incoming arrays. Single new letters are one-cell
   inputs. In the absolute step estimate, an array with
   $b$ passive slots pays $P_l^b$ as in Period §2.2.
   Indeed the path sums multiply on the ordered copies,
   and the second moment and at most six differentiations
   still have costs at most exponential in $b$. An end
   retains its copy and cannot be a target of a Wick hit.
   There is no new choice of assignment at the output.
   Rescaling the inputs of Connected (3) by $P_l^{-b}$
   therefore gives the very same positive majorant before
   undoing the rescaling. The extra cost upon undoing it
   for the whole set is at most $P_l^{2|K|(m-1)}$.
   Thus in Period (4) replace $P_l^{2(m-1)}$ by this
   power and take $\kappa_*$ there for the physical list
   (with $\Delta=4$ if it is empty). The additional
   $2|K|\log P_l$ per $m-1$ is absorbed at late scales
   exactly as in that induction. A common threshold works
   for every tuple. At earlier scales divide each passive
   mark radius by $P_l$ on that step, at a bounded total
   cost per cell. No subtraction with positive passive
   degree was used.
3. The scalar sums are those of Period §3. In the
   restoration, at most $1+|K|$ copies of the exterior
   space occur at $s$. Passing to absolute coordinate
   sums in **every** copy costs at most
   $2^{6(1+|K|)(d/a_s)^4}$ by the same dimension bound,
   and concatenating the ordered coordinates costs at
   most one in that sum. In particular the estimate
   does not use a dimension at $\max t_i$.

It follows that for $M=d/\ell$ and the chosen cell side
$\ell$, the filled estimate is
$$
 C^{M^4}\exp\!\big(Cd^4+C_{s,k}(d/a_s)^4\big)
                 \prod_c\|Y_c\|_{L^1}.                            \tag{7}
$$
Only the reference norms on disjoint reads have factored.
The threshold for taking the cutoff limit in this estimate
can depend on the fixed levels and period. Take that limit
first, then apply the four reflection inequalities to the
actual observation with identities elsewhere, as in Period §3.
The power $1/M^4$ in (7) gives the claim. Undo the scaling.
Summing the resulting bound with some $t_i\ge n$ proves
(3) for the local reads. The period limit for each finite
sum is the one of Limits (8)–(9) at the largest observation
level in the sum, using the same finite kernels. The uniform
tail gives the limit of the series. Fixed later draws and
the common Haar graph act as in Period §1. For smooth joint
tests one first uses tensor products and then the absolutely
summable Fourier expansion with the fixed losses of Limits §4
and one derivative on each changed argument.

## 4. Ordered operations on the measurement

Use formal ordered rows $B_s u_N X$ with $u$ a smooth
spin matrix, including $u=1$. Define an even derivation
$\partial_g$ on the measured word only. Keep every coefficient,
the links, the physical list and the draws fixed. On one row
its rule is
$$
               B_s u_N X\longmapsto B_s (u g)_N X.
$$
In a product sum once over the positions. This convention
comes from acting on the microscopic column $X$ by $g_N X$.
For the commutator with $\partial_h$ the actions on different
positions cancel pairwise. On the same position the products
are $u h g$ and $u g h$, respectively. Consequently
$$
             [\partial_g,\partial_h]=\partial_{h g-g h}.            \tag{8}
$$
All sides of (8), and each individual ordered term before
subtraction, have both limits by Theorem 1. The same proof
works inside any finite string of these derivations. Their
brackets satisfy Jacobi since the pointwise matrix product
is associative. With complex parameter $z$ the flow replaces
each $u$ by $u\exp(zg)$. Its Taylor series passes through
the limits on compact $z$ sets by the multilinear $C^1$
bounds in §§2–3 and the exponential series in that norm.

The operations are on the **labeled observations before
pairing**. No action on a quotient by vanishing correlations
is asserted. This result leaves the physical fields fixed.
A $D$ term of a centered deletion, a gauge variation and a
Ward identity for a full source functional each require
further input.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
