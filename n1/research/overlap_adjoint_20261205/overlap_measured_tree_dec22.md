# Rotating all scales of a measured terminal tree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **3999cbbf7c2e255828b6650988f9ef320b6b4492**.

## 1. A bound in the original probability

Use [the positive extension (1)–(6)](overlap_measured_metric_dec22.md)
at **c43cc5c6f34e30bcb785d1d1d75b028a6bc28bc0** with its
unchanged massless thermal law, fixed grid and
$N^{-8}\le\mu\le1$. The top probability in the conclusion
has density $T_b w/Z_T$ in product Haar $dU$. Use
$M=(D+tQ^TQ)^{-1}$ on $T_b>0$. In the actual
[terminal trees §2](overlap_quartet_tree_dec19.md)
give edge $e$ length $1/d_e$ of the positive extension (1).
Write $\omega_\mu(x,y)$ for path length between two sites,
infinite between different terminal cells. Let $E_x$ be
the projection on all spin and color entries at site $x$.
Take
$$
 \begin{aligned}
 p_\mu(x)&=\|E_x K^{-1}\|_{\rm HS}
            =\sqrt{\operatorname{Tr}(E_x\mathcal R)},\\
 Y_\mu(s)&=b^{-4}
       \sum_{\substack{x,y\ \mathrm{sites}\\\omega_\mu(x,y)\le s}}
                                      p_\mu(x)p_\mu(y).
 \end{aligned}                                                       \tag{1}
$$
Here $K=\Gamma D+\mathrm i\mu$ and
$\mathcal R=(D^\dagger D+\mu^2)^{-1}$. The quantity at a site
in (1) is a local resolvent norm. For all $\epsilon>0$, $B>0$
and uniformly in the floor,
$$
 \boxed{\displaystyle
 \mathbb P_{\rm top}\left\{8\mu\|M\|\le1,\
    \|Q\mathcal R^{1/2}\|_{\rm HS}^2
                         >N^\epsilon Y_\mu(N^\epsilon)\right\}
                  \le C_{\epsilon,B}N^{-B}.}                        \tag{2}
$$
In particular there is no test on any prescribed string of
links, no global trace test and no translation of $Q$.
The size of (1) is a separate question.

## 2. Splitting the tree, including the links inside long runs

Work at fixed samples $g,u$ of the positive extension. Temporarily
give edge $e$ length $1/\widehat d_e$ from (3) there, at most
one. Fix $R=N^{\epsilon/4}$, reducing $\epsilon$ first to at
most one if necessary. The following partition and velocities
use only these fixed lengths and the actual tree.

At each nonleaf vertex choose one child with the most descendants,
counting the child itself and breaking ties in axis order.
Call the edges to these children heavy and the other edges light.
On a light edge the subtree size at least halves. Thus there
are at most $4\log_2 b$ light edges on a path starting at
a cell root. Removing light edges leaves chains, possibly
single vertices. Give a chain the level equal to the number
of light edges from the root to its first vertex. A path meets
at most one chain of each level, and traverses just an initial
part of that chain. These assertions concern the fine-site
tree, using all intermediate sites inside every long run.
In particular a path turning inside a run ends its traversal
there if it takes the light edge at the turn.

On a path to a site $x$ take the **last** chain on which
the traversed length is at least $R$. If none exists,
assign $x$ to the root group of its cell. Otherwise, in
that chain take the distance $v$ traversed and a nearest
positive integer $k$ to $v/R$, with ties rounded down.
Assign $x$ to this chain and $k$. Keep the level and the
residue of $k$ modulo three as the outer group labels.
There are at most $C(1+\log N)$ outer groups, including
the root case. In each group write $C_i$ for the nonempty
sets assigned to the separate chain and integer pairs
(or to individual roots). Two sites of the same $C_i$
are within $C(1+\log N)R$ of each other in the frozen
metric. Indeed their exit positions on the chain differ
by at most $R$ and each later chain contributes less than
$R$ in addition to the intervening light edges. For the
root case bound both paths from the root.

Fix a terminal coordinate row and one nonroot outer group,
using only its sets in the cell of that row. For an assigned
pair $i$ define on its chain the piecewise linear function
$$
             h_i(v)=\max(0,1-|v/R-k|).
$$
It vanishes at the chain start. The center $kR$ may lie
past the end of the chain. Write $a_{ie}$ for its final
minus initial value across an oriented edge of the chain,
zero on all other edges. For different selected pairs the
supports on edges are disjoint: the intervals for the
same chain have gaps at least $R>1$. On (4) of the
positive extension and its relaxations,
$$
 \begin{aligned}
 |a_{ie}|&\le 1/(R\widehat d_e),\\
 \sum_{\substack{e\\\mathrm{tree\ edges}}}d_e a_{ie}^2
    &\le C R^{-2}
        \sum_{\substack{e\ \mathrm{edges}\\a_{ie}\ne0}}\widehat d_e^{-1}
       \le C R^{-2}(2R+2)\le C'/R .                               \tag{3}
 \end{aligned}
$$

Choose a unit Pauli generator $X$ for each chain, in its
initial frame, with axis perpendicular to the row color
transported down to that frame. This uses only preceding
links at lower levels and the possible incoming light
edge. The same generator is used on the entire chain.
With $W_e$ the strict prefix on it, use the motion
$$
 U_e\longmapsto
       \exp\!\left(W_e^{-1}XW_e
                   \sum_{\substack{i\\\mathrm{pairs\ on\ chain}}}
                        a_{ie} y_i\right)U_e .                      \tag{4}
$$
Links outside those chains are fixed. Every prefix of
length $v$ gains on the left the exponential of $X$ times
$\sum_{i\ \mathrm{on\ chain}}h_i(v)y_i$. In particular
all conjugated generators in (4) are constant on the
orbit. This proves commutation and the group law, and
the triangular translation preserves product Haar for
each fixed $g,u,y$. No periods for the real $y_i$ are
needed.

Every site in $C_i$ of the selected row gains just the
angle $h_i(v)y_i$, with $1/2\le h_i(v)\le1$ at its exit.
The two adjoint frequencies are $\pm2h_i(v)$ with no
constant term in that row by perpendicularity. Each entry
of the **entire** $Q$, including every other row and site,
uses at most one coordinate with frequencies of absolute
value at most two, possibly zero. This follows from
the single chain at this level and telescoping, even
on a path continuing through many changed links.
The thermal seam signs are fixed. Choosing the common
axis before taking (4) is essential for the cancellation
along a chain.

## 3. Paying for the density with its original integral

We give the details of the use of
[the angular estimate §§1–4](overlap_sparse_angles_dec22.md)
at **c82ead509f259b1336ef3e462b95357598d1cb58** and
[the density comparison §§2–3](overlap_aligned_transport_dec22.md)
at **ad12915f64e44f08b147efb95e329a8db5284b6d**.
Use the windows $P$ and the scalar $F$ of the positive
extension §3 and put
$$
       p=w p_{\rm hard} H,\qquad T_b w H=c_b^{r/2}p F^{1/4}.
$$
Here $H$ is the conditional sample density. Integrals in
this section are against $dU\,dg\,du$. The starting set
has $8\mu\|M\|\le1$ and the sample bounds (4) of the
positive extension. Work on one of its finitely many
separated windows. Set $a=\epsilon/32$, $\Lambda=N^{-a}$,
$0<8u_*<a$. The variable $u_*$ controls angular displacements
and is independent of the face samples.

* By (3) the velocity matrix in the link metric has norm
  at most $C R^{-1/2}$. Every bounded number of changes
  of size at most $N^{4u_*}$ stays inside the next
  relaxation by the positive extension. The mixed log
  derivatives of $p$ of any fixed order $j\ge2$ cost
  at most $C_j\Lambda^j$ there after absorbing logarithms.
  The smooth window and sample cutoffs have the same
  bounds for $j\ge1$ in each coordinate.
* Expand $F$ in the fixed number of factors per term
  of [physical density (8)](overlap_aligned_density_dec22.md).
  The degree of the frequency support in (4) is bounded
  by a fixed $d$ by §2. For each order $j$ the derivative
  tensor of each coefficient, with the phases kept outside,
  has Hilbert–Schmidt norm at most $C_j N^c\Lambda^j$
  with the **same** exponent $c$ at all orders. Indeed
  contract physical density (9) in each slot using (3),
  obtaining (10) there for $P,D,GP,J^2,\mu\widetilde D^{-1}$.
  The remaining powers of $\mu^{-1}$ are polynomial.
  The number of terms and coordinates is polynomial,
  and every phase obeys the same change of base point
  law by (4).

For completeness let $b_i=\partial_i\log p$. Except for
joint top probability smaller than any inverse power on
the starting set, fewer than a fixed $m_1$ indices have
$|b_i|>N^{-3u_*}$. In fact on $m_1$ such coordinates use
angle displacements of size $N^{4u_*}$ with the favorable
signs. As in density comparison §2, keep all phases
and Taylor expand the coefficients to order $k_1$ with
error $o(N^{-C_1})$ on every subset. This is possible
because $\Lambda N^{4u_*}=o(1)$ and $C_1$ is fixed in
the lower bound for $F$. For $m_1>d+k_1$ the alternating
sum of the truncated values is zero. Some nonempty subset
keeps $F\ge2^{-m_1}N^{-C_1}$ while increasing $\log p$
by at least $N^{u_*}-O(\Lambda^2 N^{8u_*})$. Summing
the integrated comparisons over the polynomially many
choices proves the exception estimate. Enumerate the
indices by the deterministic tree order, skipping empty
sets. This enumeration can depend on the samples.
For a fixed index list the changes preserve $dU$ on
each sample fiber. The total integral after the changes
is bounded by $Z_T$ on integrating the samples, even
when the admissible fiber domain depends on $g,u$.

For each possible exceptional list, remove its coordinates
from (4) and its sets from the observed sum only. Use
the following consequence of the two cited estimates.
There is a common smooth cutoff in the angular variables
$0\le\chi\le1$, one on the covered starting set, supported
in a relaxation $\mathcal E$ with
$$
 \int_{\mathcal E}p\,dU\,dg\,du\le N^{C_3}Z_T,\qquad
 \left|\partial_i^j(\chi p)\right|
       \le C_j N^{-u_* j}\mathbf1_{\mathcal E}p
       \quad(0\le j\le J_0).                                       \tag{5}
$$
Here $i$ is any remaining coordinate. The exponent $C_3$
is independent of the requested finite derivative order
$J_0$ and of the moment order below. To see this use the
smooth sample and spectral cutoffs, the smooth maximum
of the two signs of $N^{3u_*}b_i$ cutting off from one
to two, and the squared Taylor norm of angular estimate
(4)–(5) applied to $F$. Its scale is $N^{u_*}$.
The higher log derivative bounds above control all the
positive derivatives of the arguments $N^{3u_*}b_i$.
The detection threshold in that estimate uses the
initial polynomial lower bound, independently of
the Taylor order chosen for $J_0$.

On this support angular estimate (6) charges the
indicator to $N^C$ times a sum of integrals of $F^2$
after changing only a bounded number of coordinates
by at most $N^{2u_*}$ each. Both that number and $C$
are independent of $J_0$. The initial $|b_i|\le2N^{-3u_*}$
and second log derivative bound keep the ratio of $p$
within a factor $e$. Use $F^2\le N^{C'}F^{1/4}$ there,
then (4) at fixed samples followed by integration in
$g,u$, giving the first bound of (5). The physical
density remains in the comparison also when $F$ can
vanish on $\mathcal E$. For fixed samples on which
the partition is defined all motions are smooth in
$U$ on the working support. The margin cutoffs there
bound every margin away from zero for those samples.
Angular integration by parts therefore has no boundary
term. The estimates just obtained justify integration
over the sample values. No derivative of a threshold
in (3) or of the choice of a chain with respect to
a gauge variable occurs.

## 4. The moments with different frequencies inside one chain

Write $R_i$ for the part of the selected row supported at
$C_i$. For this nonempty group put
$$
 L_i=b^{-2}\sum_{\substack{x\in C_i\\\mathrm{sites}}}p_\mu(x),\qquad
 \Theta=\sum_{\substack{i\\\mathrm{all\ pairs\ in\ group}}} L_i^2,\qquad
 X=\Theta^{-1}\left\|\sum_{\substack{i\\\mathrm{remaining\ pairs}}}
                                      R_i K^{-1}\right\|^2.
$$
These are all at the current field, with $C_i$ frozen.
The positive $\Theta$ includes discarded pairs. It is
at least $c b^{-4}$ since $\|K\|\le2$.
Moreover $\|R_i K^{-1}\|\le L_i$ by the site weights.
In the derivative of $E_xK^{-1}$ the initial $E_xK^{-1}$
remains, with the other factors bounded at total order
$j$ by $C_j\Lambda^j$ in operator norm by the estimates
in positive extension §2 and (3). Thus
$|\partial_i^j p_\mu(x)|\le C_j\Lambda^j p_\mu(x)$ by
first differentiating the square, then its positive root.
This also bounds derivatives of $\Theta^{-l}$ by
$C_{j,l}\Lambda^j\Theta^{-l}$ for each fixed $l$.

For every positive integer $l$ and every $B'>0$,
choose $J_0$ sufficiently large in (5). Then
$$
   Z_T^{-1}\int X^l \chi p\,dU\,dg\,du
                     \le C_l N^{C_3}+C_{l,B'}N^{-B'}.               \tag{6}
$$
Expand the power into $2l$ positions indexed by the pairs.
For an assignment containing a singleton, expand that
single row on its sites and its two frequencies. At its
site the absolute frequency is at least one. No other
row in this assignment changes on the singleton angle.
Move $J_0$ derivatives by Haar integration by parts to
$\Theta^{-l}\chi p$ and the inverse factors, dividing by
the frequency each time. The frequency can be sample
dependent and is fixed on this orbit. For example
$\|\partial_i^j K^{-1}\|\le C_j\mu^{-1}\Lambda^j$.
Consequently the absolute integrated cost divided by
$Z_T$ per term is at most
$C_{l,J_0}N^{C_3+20l-u_*J_0}$ by (5). At most
$2N^{8l+4}$ assignments with the extra site and phase
choices occur. This proves the second term of (6).
Complex conjugation merely reverses a frequency.
There is **no division by a difference** of two
frequencies on the same pair.

For all other assignments keep each row together.
In a part of size $h\ge2$ of the partition by equal
indices, the sum of $L_i^h$ is at most $\Theta^{h/2}$.
Dropping distinctness between parts gives a bound
$C_l\Theta^l$ on the entire sum, cancelling the
normalization. Apply (5) to obtain the first term in (6).
The omitted pairs have total norm at most $m_1\sqrt\Theta$.
The root group uses only one set for each terminal
coordinate row and has squared norm at most its own
$\Theta$, without any rotation.

On the starting set use $c_b^{r/2}F^{1/4}\le N^C$
to return to the joint top density. Choose $l$ large
in (6) for the threshold $N^{\epsilon/2}$ on $X$,
covering any requested inverse power, the polynomial
number of exceptional lists and the choices of row,
group and window. Then choose $B',J_0$ and the Taylor
order as in (5). With the resulting exception every
group of that row has squared norm bounded by
$C N^{\epsilon/2}\Theta$. For that row the sets of all
groups partition its terminal cell. On the initial
sample bounds their internal distances in the **actual**
metric are at most $C(1+\log N)R\le N^\epsilon$ for
large $N$. Hence the sum of their $\Theta$ is bounded
by (1) at $s=N^\epsilon$. Adding the groups by
Cauchy–Schwarz costs $C(1+\log N)$ and summing the rows
costs at most $r$, absorbed by the remaining power.
Finally $\|QK^{-1}\|_{\rm HS}^2=\|Q\mathcal R^{1/2}\|_{\rm HS}^2$.
The sample failure probability is uniformly smaller
than any inverse power at **each** $U$. Marginalizing
therefore proves (2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
