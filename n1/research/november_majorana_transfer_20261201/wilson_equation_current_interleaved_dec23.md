# The Wilson three-slot coefficient on the interleaved tree

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana
E07, E10, E12 and E13 at C14 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC. Use
[the task, symbols and signed domains](wilson_equation_current_target_dec23.md),
[ordered tensors (1)–(7)](wilson_equation_current_tensor_dec23.md)
and [the time-last result](wilson_equation_current_limit_dec23.md),
blob **4adab53da42925ae99ab75b0c9407d87dec06c30**.

## 1. Which coefficients have an unsubtracted answer

Take $k=l+c+3r$ with the original equation subtraction.
Transport every ordinary and equation row by the **original
interleaved** time-first ternary path. Of the $n$ explicit
clovers, choose any subset for this same path, the others
using the path in spatial order then time. Count the chosen
clovers and the $c$ currents together as $h$ labels. The
other $n+c-h$ labels are called vertical below, referring
to the last part of their paths. Keep all original powers,
including the $1/g$ on each current and breaking. In the
bounds below write $M=8(k+l+c+r+n)+2$ as in the time-last
result. Use the terminal observations and norm $\mathcal A_s$
there. Every estimate holds also after division by the
vacuum density $H_\emptyset$.

* If $h$ or $n+c-h$ is odd, the original reading obeys
  $\mathcal A_s(g^{-r}H)\le o(1)\|\Phi\|_{C^M}$. This
  includes one current and any number of vertical clovers.
* If $h=0$, use the rule $\mathcal J$ of the time-last
  result **with all four axes** in each breaking tensor
  (6) of ordered tensors. Thus
  $$
       \boxed{\displaystyle
          \mathcal A_s(g^{-r}H-\mathcal J)
                          \le o(1)\|\Phi\|_{C^M},\qquad
                         \mathcal J=0\quad(r\ge1).}                 \tag{1}
  $$
  This is unsubtracted in all the curvatures. In particular
  the three-equation test that gave $-2$ on the time-last
  paths gives **zero** here. It uses no external clover.
* For $h\ge1$ at every parity the result is zero up to
  $o(1)\|\Phi\|_{C^M}$ after the following single contact
  prescription, applied to $g^{-r}H$. There is no operation
  on the vertical clovers. The unknown original terms are
  localized in §3.

Put $A=\lceil\beta^5\rceil$. At the actual sites allow pairs
of the $h$ labels at maximum distance at most $2A$ in the
common lift. At each pair use the average $P_{ij}$ of the two
evaluations moving one physical argument to the other. Use
$$
   \Phi^{\rm sub}
     =\sum_{\mathcal M\ {\rm disjoint\ allowed\ pairs}}
          (-1)^{|\mathcal M|}
               \left(\prod_{\{i,j\}\in\mathcal M}P_{ij}\right)\Phi . \tag{2}
$$
This is the zeroth Taylor version of
[the common prescription (2)–(3)](wilson_spacetime_pairs_dec22.md),
blob **7cee974cd803200165eea6a97e99d3a4e6287cee**.
Pair selection and evaluation use just the original current
and indicated explicit clover arguments. No equation partner
has been chosen. The empty product is one. No field is moved.
All added distributions are supported on the indicated
diagonals and the rule is unchanged under relabeling.

## 2. Isolating the relative paths

After the determinant in ordered tensors (3) each of the
$h$ labels gives one interleaved carrier, each vertical
label one vertical carrier, and each breaking three
interleaved carriers at $v,v,w$ with $w$ an actual neighbor
of the anchor $v$. Take out $g^r$. The anchor and ordinary
contact sums each have $a^4$ and every clover has $a^2/g$.
We use the interval length $d=3^{\lfloor\sqrt j\rfloor}$
of [local words §1](wilson_equation_current_words_dec23.md),
blob **1d769016552aa89c26f42ae65c4bade538f2a84c**.
In this proof $d$ always denotes that length.

At fixed anchors apply [the endpoint test §§2–3](wilson_magnetic_density_dec23.md)
to the $n+c$ clover endpoints, allowing the triple paths
as extra fixed sinks. Here are details for this use.
If an endpoint is farther than $2A$ from every other path,
terminal line and cell root, its last $A$ bonds contain a
free straight piece of length at least a constant times
$\beta^4$, even on deleting the bounded number of local
links. Its integrated contribution is negligible to every
power of $N$ by [strips (1)](wilson_cell_strips_dec22.md).
The terminal Fourier sum has only polynomial cost in
$\beta$ by density §3. The triple paths are monotone with
bounded multiplicity and the joining links add just a
bounded number of factors, so the same single-bond estimates
apply.

Otherwise choose an arrow from each clover endpoint to
a distinct label whose path is close, or to a fixed sink.
Each directed cycle of length at least two has $C b^4$
choices of a first endpoint, followed by a fixed power of
$1+A$ for the others. Indeed all four coordinates increase
along the arrows up to $2A$ error. Each noncycle label
has at most $C b(1+A)^4$ choices once its successor is
given, using the length of the successor path, also for
the bounded set of terminal lines near support. If there
are $u$ cycles containing a total of $v'$ labels, the
post-weight bound at fixed anchors is
$$
                C\beta^P b^{4u+(n+c-v')-2(n+c)} ,
               \qquad 2u\le v'\le n+c,                             \tag{3}
$$
with fixed $P$. This is bounded by a polynomial in $\beta$
and loses at least $b^{-1}$ unless all labels form two-cycles.
The two positions of a two-cycle are within $2A$ of one another.
The estimate is valid on arbitrary further position restrictions.
There are only boundedly many choices of graphs.

We list the discards used next. They are made on the original
word with the full cost (3).

1. Discard an anchor within one step of any face of its
   ternary $d$-cell. Discard a two-cycle whose first position
   is within $3A+3$ of any face of its $d$-cell. These losses
   are at most $C(1+A)/d$ in the respective free counts.
   Thus each group has a single $d$-cell. Also discard groups
   closer than $30d$ to any face of a $b$-cell, with loss
   $C d/b$. A group means one anchor with its neighbor or
   one two-cycle.
2. Exclude a group center within maximum distance $20d$ of
   any path from a **different** group, or of a terminal
   grid line near the support. To count this choose the
   other group first. The center has at most $C b(1+d)^4$
   choices, in place of $C b^4$. The short offset choices
   still cost only a polynomial in $\beta$. This includes
   proximity of two group centers. Exclude also any two
   clover groups with equal spatial reference sites, at
   loss $C b^{-3}$ in a free count.
3. Outside these exclusions the last $A$ bonds on each nearby
   terminal product are unused, apart from a bounded number
   of local bonds. A path reaching such a bond would have
   to approach the upper cell face in its direction. As
   in density §3 the total of nonzero terminal lists is
   negligible. The same argument gives this conclusion with
   no clovers. All subsequent calculations concern the
   constant coefficient.

All losses tend to zero after the polynomial in (3), since
$d=N^{o(1)}$ grows faster than every power of $\beta$.
The ordinary arguments can be held fixed. Moving a neighbor
argument in the test to the anchor has error at most
$C a\beta^P\|\Phi\|_{C^1}$.

A mixed two-cycle cannot contribute. The vertical member
uses its final time line through the slab between $2d$ and
$3d$ steps below the bottom time of the common $d$-cell.
At those heights the interleaved member is still in its
prefix with digit places at least $d$. Every temporal
bond on that prefix has all spatial coordinates multiples
of $d$. The vertical member has its spatial coordinates
off these planes by the first discard. Its indicated
straight segment consequently occurs just once, away from
all other groups and local leaves. Strips (1) makes the
term negligible. This argument uses the prescribed two
trees, not an estimate on the separation of their endpoints.

## 3. The terms on current and curvature diagonals

The remaining two-cycles are like pairs. Hence both counts
are even. This proves the first assertion of §1. For $h>0$
every surviving interleaved pair is isolated among allowed
partners in (2). Therefore (2) includes a factor $1-P_{ij}$.
The mean value theorem gives $C a A\|\Phi\|_{C^1}$ even
with the other disjoint evaluations. This proves the third
assertion by (3). On discarded tuples all evaluations are
uniformly bounded and the needed support enlarges by at
most $2aA$ per argument.

More precisely for even $h>0$ the original result up to
the same vanishing error equals the sum over **perfect**
allowed matchings of the $h$ labels with test
$\prod_{\{i,j\}}P_{ij}\Phi$ and coefficient $+1$ per
matching. Keep the entire original word in this expression.
Indeed on a surviving tuple there is just one such matching
and the full evaluation differs from the original test by at
most $C a A\|\Phi\|_{C^1}$. This description does not set
the value of an interleaved raw clover pair, or replace it by
the vertical value.

## 4. The triple trace with all vertical clovers kept

It remains to prove (1). For a triple, let $P_v,P_w$
denote transport to its $d$-cell corner along the low
digits. Use the fundamental matrices for these paths and
the actual joining matrix of ordered tensors (5). Write
$$
         L(v,w)=\frac13\operatorname{tr}_{\rm adj}
               \operatorname{Ad}\big(P_v U_{v\leftarrow w}P_w^{-1}\big).
                                                                    \tag{4}
$$
The common higher prefix ends at the $d$-cell corner.
Its last $A$ bonds are away from every other group, and
strictly before the remaining paths by monotonicity.
The anchor is far from the lower $b$-cell faces, so these
bonds exist. On a straight subsegment of length at least
$c_0\beta^4$ retain only the trivial component of the
common adjoint conjugation in ordered tensors (5).
The bound on the other components follows by strips (1)
after deleting possible local bonds. Equivalently take
one independent Haar average on the insertion there.
Conjugating a matrix in the irreducible triplet and
averaging gives its trace divided by three times the
identity. Thus the entire change from (5) equal to identity
is exactly the factor (4), up to a negligible error. No
change was made to the weight. This factorization is of
the color tensors before taking their joint expectation.

For a vertical pair on different spatial sites, one of
its vertical segments just below the common $d$-cell is
free as above, so it drops out. For a pair on one line
apply the same Haar argument on a free segment below
both times. This gives their dot divided by three, their
inverse metric entry and the true relative vertical
transport. No other factors use the selected segments.
Move the two test times to the start of their length
$d$ interval at cost $C(d/b)\beta^P\|\Phi\|_{C^1}$.

For each unordered pairing restore the independent sums
over all pair lines and all ordered times within each
common interval. Keep the triple restriction that the
neighbor is inside the same $d$-cell. Here the first
discard of a pair near its $d$-cell faces needs care:
a crude factor $d$ for every enlarged pair would lose
this gain. First restore the terms with some time
difference above $2A$. Except on intersecting lines or
near a triple, the long relative vertical path itself
has a free nontrivial straight segment of length at least
$c_1 A$ after removing local bonds. Its integral is
negligible even with all the enlarged counts. Equal
spatial lines among pairs, or a line approaching a
triple within $20d$ at the heights of the relative
path, cost $C(1+d)^4/b^3$ in a free count, and can be
bounded at the enlarged price $C(\beta d)^{(n+c)/2}$.
The latter count uses that the triple in (4) has no
remaining long prefix. Now with every relative difference
at most $2A$, all the original positional discards are
restored at polynomial cost in $\beta$, by the same
counts as before. On the retained tuples the near
partner is unique. There is no extra permutation of
two-cycle representatives. This gives the products of
$Q$ of words §1 with $s=d$ in the same expectation as
the factors (4). Each pair has the outside factor
$36^{-4}$ from $a^4$. The anchor factors have their
original $a^4$.

Take any fixed ternary power $D$. The anchors at which
the chosen neighbor crosses a $D$-cell boundary cost
$C/D$ in upper limit by words (1), since the remaining
loops (4) are each confined to a $d$-cell. This step is
**after** restoration of the complete pair averages.
For the other anchors (4) reduces to the loop inside the
$D$-cell since the rest of its prefix cancels in the
trace. It is a finite list of fixed patterns selected by
the residues of the anchor modulo $D$. Apply words (2)
to replace every such trace by one, its value at identity
links. Remove the residue exclusions at cost $C/D$ on
the scalar quadratures also. Taking the cutoff upper
limit first, then $D\to\infty$, replaces every joining
matrix by identity in the limiting tensor.

For these statements on a joint test, use the separated
Fourier series of [cells §4](wilson_magnetic_cells_dec23.md).
After the position identifications its terms are products
of bounded spatial factors and smooth true time factors,
including those at each anchor. At fixed $D$ there are
finitely many masks. The sums with a boundary restriction
are bounded by words (1) times the fraction of allowed
anchors. Thus the absolutely summable tail is uniform on
the stated test ball, without a constant growing with
$D$ for that tail. The same holds for the ordinary contact
quadratures. The continuum quadratures give one four-volume
per anchor, ordinary pair and clover pair. The vertical
coefficients are exactly cells (1). Both orientations on
all axes now enter with equal weight. Their sum is zero
by ordered tensors (6)–(7) for each breaking. The vacuum
inverse bound in density §4 proves the conditional statement.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
