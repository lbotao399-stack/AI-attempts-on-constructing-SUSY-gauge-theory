# The high complement of microscopic cell averages in the overlap inverse

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Adjoint overlap,
D01.2 for Xu U1. Input ffd6992fd9c9513072f47e32dfcc9298c38e0f24. Research in this
directory. [Exact checks](check_gap_cell_projection_dec28.py)
cover the rational margins, matrix identities and path counts.
No grade change.

**Result.** At the fixed selected physical period, the contribution
from eliminating the directions orthogonal to the cell averages
satisfies (3) below. In particular the high-action and intermediate
plaquette terms are $o(a^2)$ for *any* row with the polynomial
envelope in (2). This includes arbitrarily small overlap singular
values. The proof uses neither a density assumption for an isolated
quaternionic line nor any sign assumption on a wave renormalization.
The cell contribution (4) remains to be estimated.

## 1. The statement

Use the common original massless law, target, period, trajectory and
marked expansion of [Boxes §§1–5](gap_marked_boxes_dec28.md),
including the specified deficit bound. All estimates below have
the same dependence on those inputs. We use
[Core (1)](gap_low_core_dec28.md) and
[Action (7)–(8)](gap_overlap_action_dec28.md) deterministically.
For context the earlier
[sparse IMS reduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-microscopic-rough-Schur-sparse-IMS-rare-inclusion-dec27.md)
(blob ce452018a18066be50d994175943d5f6acebc635)
uses all flagged cells as rough coordinates. Here we choose a
separate threshold in a proof about the inverse and keep precisely
the same physical source and distribution. The observation used
below is specified independently of any terminal renormalization
map.

Write $x=\log(1/a)$, $a=a_N$, $n\asymp a^{-1}$ the fine side.
Let $H=D^*D$, $K=D^{-1}-I$, $C=H^{-1}=I+K^*K$ on the invertible
stratum. Use the spectral projection
$E_q={\bf1}_{0<|D|\le q}$, $q=a\delta$, $0<\delta\le1$ fixed.
Take a fixed rectangular partition into cells of integer widths
between $h$ and $2h$, $1\le h\le x^{1/10}$. In each cell use a
root and shortest paths in fixed coordinate order from each vertex
to that root, with the actual spin seam signs. Define $Q$ by the
transported sum divided by the square root of the number of vertices,
with all spin-colour components. Keep the row on every cell. One
may also omit it on any measurably selected subset of the
exceptional cells specified below. The retained rows are orthonormal. Put
$$
 \begin{split}
 P&=I-Q^*Q,\qquad
 G=P(PHP+I-P)^{-1}P,\\
 C_{\rm cell}&=C Q^*(Q C Q^*)^{-1}Q C,\qquad
 C=G+C_{\rm cell}.                                               \tag{1}
 \end{split}
$$
An inverse on a zero-dimensional space gives the zero summand.
The last equality follows by left multiplication by $PH$ and by
$Q$, which determine a vector since $H>0$ on $\ker Q$.

For an arbitrary measurable row, written as a column, require
$$
                 |f_i|\le a^2 p_0(x)                             \tag{2}
$$
at every fine slot for a fixed polynomial. Additional randomness is
allowed with the same gauge marginal. There are constants $c_0,c_1>0$ and
a polynomial $p_1$, independent of cutoff and $0<\delta\le1$, such that
$$
 \mathbb E_0\|E_q C^{-1/2}G f\|^2
 \ \le c_0 q^2 h^4\,\mathbb E_0\|f\|^2
                   +p_1(x)(a^{2.12}+q^2 e^{-c_1 x^{0.52}}).                  \tag{3}
$$
The expectation is only in the probability law. The marked
upper estimates that justify it retain the undivided singular
source coefficients.

In particular if $h^4\,\mathbb E_0\|f\|^2=O(1)$, to bound
$\mathbb E_0\|E_q Kf\|^2$ by $O(a^2)$ it suffices to prove
$$
             \mathbb E_0\|E_q C^{-1/2}C_{\rm cell}f\|^2
                        \le C_0 a^2 .                             \tag{4}
$$
Indeed $|K|^2=C-I$ and $E_q$ commutes with both $C$ and $K$.
The norm of $E_q C^{1/2}f$ is between the norm of $E_q Kf$
and $(1-q^2)^{-1/2}$ times that norm. Combine (1) with the
$L^2$ triangle inequality. Conversely the same argument gives
(4) from that inverse bound, with changed constants. A uniform
constant in (4) as $\delta\downarrow0$ for two rows would give
$O(\delta)$ total variation of their sharp first-inverse pairing
on the low window in physical units. Explicitly, on the window
$|K|^{-1}\le q/\sqrt{1-q^2}$. Apply Cauchy–Schwarz to the two
$K$-weighted rows, with factors $a^{-3/2}$ on each, first on
disjoint spectral pieces, then over the pieces and the actual law.
A bounded scalar multiplier costs its supremum.

For the gamma trace of the current the
[finite-cutoff inverse orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-actual-finite-cutoff-gamma-trace-R-beta-half-via-local-flux-and-scalar-history-dec27.md)
(blob 85a19512d5dd465a06afba242109790677e0efd8)
gives the application under its scalar-history and flux inputs.
Indeed the coefficient of the $F/g_N$ row is $O(\beta_N^{-1})$.
The curvature is bounded on the collar, $g_N^{-1}=O(\sqrt x)$,
and the profile bounded. Thus $|f_i|\le c a^2 x^{-1/2}$,
$\|f\|^2\le c/x$ and the first term of (3) is already $o(a^2)$
throughout this cell range. We do not assign this orientation
to an arbitrary current.

## 2. A deterministic decomposition of the cells

Set $R=\lceil x^{0.24}\rceil$ and $u=x^{-0.24}$.
Use the full Wilson action of the faces meeting a radius $10R$
box about a representative site of a cell. If it exceeds $7.30$,
call the cell bad. All slots in the cell use that same event.
On the rest, call a cell exceptional if any elementary face internal
to the cell has chord $>u$. In the optional omission convention above
one may omit the row on any cell with this latter chord property,
including one that is also bad. This threshold is used for a matrix
estimate only. The original startup threshold remains $t$ of Boxes.

Let $P_1$ be $P$ restricted to nonbad cells, $P_0'$ its restriction
to cells neither bad nor exceptional. They are orthogonal projections
since $P$ acts by cells. We use $P_0'$ to distinguish this projection
from the polynomial $p_0$ in (2). Write $G_i$ for the compressed inverse
as in (1) with $P_1$ or $P_0'$ in place of $P$. The following
estimates hold on the full admitted collar for sufficiently large $x$,
even if the full $H$ has a kernel:
$$
         \|G_1\|\le C_1 x^{0.44},\qquad
         \|G_0\|\le C_1 h^2 .                                   \tag{5}
$$
For this assertion projections are defined by the same transport
rule also on singular configurations.

To see this, use a real smooth partition of squares
$\sum_\alpha\chi_\alpha^2=1$ on the torus, with bounded overlap,
supports in boxes of radius $R$, and differences bounded by
$c\operatorname{dist}/R$. Such a partition is obtained by sampling
translates of a scaled bump on a grid of spacing between $R/3$ and
$R/2$ and normalizing in the Euclidean norm. For $v$ in the range
of $P_1$, each nonzero $\chi_\alpha v$ meets a nonbad cell, so the
faces of the tripled box lie in its $10R$ test, for large $x$.
Core (1), followed by Action (7)–(8) with all incident faces
and the bounded action, gives
$$
 \|\chi_\alpha v\|_4^2+
 \langle\chi_\alpha v,W\chi_\alpha v\rangle
                \le C_2\|D\chi_\alpha v\|^2 .
$$
Here $W$ is the covariant Wilson Laplacian of Action. Split by
chirality if necessary. Since $H$ is uniformly exponentially local
on the admitted collar, its localization error in the quadratic
form is at most $C_3 R^{-2}\|v\|^2$. Indeed the difference kernel
is $-H_{ij}\sum_\alpha(\chi_\alpha(i)-\chi_\alpha(j))^2/2$.
The same calculation applies to $W$. Hence
$$
 \langle v,Wv\rangle+\sum_\alpha\|\chi_\alpha v\|_4^2
        \le C_4\big(\|Dv\|^2+R^{-2}\|v\|^2\big).                  \tag{6}
$$

## 3. Mean-zero estimates on the two ranges

On a cell with no internal chord above $u$, pass to the root frame
by its specified coordinate paths. Comparing adjacent paths takes at
most $C_5h$ elementary swaps, each costing at most $2u$ on adjoint
links. Indeed the added step can be moved through the other coordinate
runs and cancelled or joined to its own run. The spin seam is flat
on a lifted cell. Each link thus differs from the identity by at
most $C_6 h u$. The ordinary mean of the transformed $v$ is zero.
The rectangular Neumann Poincaré inequality, obtained by subtracting
successive coordinate averages and using the interval difference bound,
gives
$$
 \|v\|_{\rm cell}^2
 \le C_7 h^2\sum_{\rm internal\ edges}|T_\mu v-v|^2
                  + C_7 h^4u^2\|v\|_{\rm cell}^2 .
$$
Absorb the last term since $h^4 u^2\le x^{-0.08}$.
We use the mean-zero condition on $v$ before localization. There
is no commutation requirement between $\chi_\alpha$ and $Q$.

For a patch in (6) meeting the support of $v$, at most
$C_8/u^2$ exceptional nonbad cells intersect the patch. Their
distinct internal witnessing faces each cost $>u^2/2$ and lie
in the same nonbad $10R$ test. Thus the number of their sites in
the patch is at most $C_9 h^4/u^2$. Cauchy–Schwarz on sites gives
$$
 \sum_{\rm exceptional\ cells}\|v\|_{\rm cell}^2
 \le C_{10}h^2 u^{-1}\sum_\alpha\|\chi_\alpha v\|_4^2 .
$$
Adding the first estimate and using (6) proves
$$
 \|v\|^2\le C_{11}h^2 u^{-1}\big(\|Dv\|^2+R^{-2}\|v\|^2\big).
$$
Here $h^2/u\le x^{0.44}$ and $R^{-2}\le x^{-0.48}$. Absorb the
last term. On the range of $P_0'$ the exceptional sum vanishes and
the factor $h^2/u$ is replaced by $h^2$. This proves (5).

## 4. Passing from nested compressions to sources

For any two orthogonal projections $J\le P'$ and $H>0$, use
$T_{P'}$ and $T_J$ for the compressed inverses, extended by zero.
Put $Z=P'-J$. Then
$$
 0\le T_{P'}-T_J=(I-T_J H)Z T_{P'} Z (I-H T_J),\qquad
 T_{P'}\le C.                                                    \tag{7}
$$
In fact $(I-T_JH)J=0$ and
$T_J H T_{P'}=T_J$, $T_{P'} H T_J=T_J$,
$T_J H T_J=T_J$. This proves the identity by expansion and the
upper bound by taking $P'=I$ with the smaller projection of
interest. Also $0\le A\le C$ implies
$$
       \|E_q C^{-1/2} A f\|^2\le\langle f,A f\rangle             \tag{8}
$$
because $\|C^{-1/2}A^{1/2}\|\le1$.

Both $G_0$ and $G_1$ have absolute row and column sums bounded
by a polynomial in $x$, deterministically. Indeed the projections
have range $O(h)$ in site distance and uniformly bounded row and
column sums by the normalized transport average. The change in
each projection under diagonal conjugation by
$e^{\tau\operatorname{dist}(\cdot,j)}$ has norm at most
$C_{12}\tau h e^{C_{12}\tau h}$ by Schur's estimate. The change
in $H$ is $O(\tau)$ for small $\tau$ by exponential locality.
For either projection $J$ the inverse of $JHJ+I-J$ has polynomial
norm by (5). Take $\tau=x^{-2}$, so the conjugated inverse still
has polynomial norm by the resolvent identity. This gives an
entrywise polynomial times $e^{-\tau\operatorname{dist}(i,j)}$
for both $G_0$ and $G_1$, summable with polynomial cost in
dimension four independently of the side.

Put $A_b=G-G_1$, $A_e=G_1-G_0$. Both are positive. By (7),
$$
 \langle f,A_b f\rangle\le\langle g_b,C g_b\rangle,\qquad
 g_b=(P-P_1)(I-HG_1) f.
$$
The column $g_b$ is supported in the bad cells, and by the preceding
row bounds $|(g_b)_i|\le a^2\operatorname{poly}(x)$ pointwise.
Use Boxes (3) since $(10R)^4t^2=O(x^{-0.04+o(1)})$ and the
box of each slot is deterministic. With (8) we have
$$
 \mathbb E_0\|E_q C^{-1/2} A_b f\|^2
               \le a^{2.12}\operatorname{poly}(x).                \tag{9}
$$
The use of two distant events in Boxes is important here. Selecting
a region of bad cells does not by itself bound the full inverse.

For the other difference use (7) with $P'=P_1$ and $J=P_0'$.
Thus $A_e f=(I-G_0H)(P_1-P_0')G_1 g_e$ with
$g_e=(P_1-P_0')(I-HG_0)f$. This column has the same polynomial
envelope restricted to exceptional cells. A given cell is
exceptional with probability at most
$\operatorname{poly}(x)\exp(-c_1 x^{0.52})$ by Boxes (1) with one
face, $s=u^2/2$ and $u>20t$, followed by a union over internal
faces. The upper bound also applies when intersected with the
nonbad condition. There are $O(a^{-4})$ slots. By (5),
$$
 \mathbb E_0\|A_e f\|^2
 \le\operatorname{poly}(x)\mathbb E_0\|g_e\|^2
 \le\operatorname{poly}(x)e^{-c_1x^{0.52}}.
$$
Here we have an operator bound on the intermediate inverse.
We can use $\|E_q C^{-1/2}\|\le q$, which supplies the full $a^2$
after squaring. Finally
$\|E_q C^{-1/2}G_0 f\|^2\le C_1^2 q^2 h^4\|f\|^2$.
Adding the three bounds by the squared triangle inequality proves
(3). The stretched exponential multiplied by $q^2$ is kept
separately. It is $o(a^2)$ and need not be $O(a^{2.12})$.

## 5. A cell source without the full inverse

There is also a way to eliminate the inverse of $Q C Q^*$ from
the unresolved term. Define
$$
             f_{\rm av}=Q^*Q(I-HG_1)f .
$$
Only the nonbad compression is used to produce it. Its coefficients
are bounded by $a^2$ times a polynomial. At a fixed field its map
from $f$ has exponentially decaying entries at polynomial range by
§4. This is a statement about spatial matrix entries. A change of
gauge variables could change discrete choices of cells. We have
made no analytic-dependence claim.

Since $P_1 H G_1=P_1$,
$$
 f=f_{\rm av}+g_b+H G_1 f .                                     \tag{10}
$$
In particular there is a direct bound
$$
 \mathbb E_0\|E_q C^{1/2}(f-f_{\rm av})\|^2
 \le C_{14}q^2h^4\mathbb E_0\|f\|^2+
   p_2(x)(a^{2.12}+q^2 e^{-c_1x^{0.52}}).                       \tag{11}
$$
The $g_b$ term uses Boxes (3) before projection, and the $G_1$
term uses the two estimates following (9). Equivalently one can use
$E_qK$ in the upper bound. Under the norm condition following (3)
the only remaining second-inverse bound is now the corresponding
one on the **same original measure** for $f_{\rm av}$. It is
equivalent, up to constants, to (4). This equivalence does not
identify $QKf$ with $K f_{\rm av}$. In particular it does not
turn a moment of a fixed terminal row into the required moment.

## 6. Larger cells with a measurable choice of root

A separate variant extends the admissible growth to any
$1\le h\le x^\gamma$ with fixed $0<\gamma<1/4$. It keeps all
rows of the following cell map and allows the root in each cell to
depend on the links. All path choices after picking a root are
still coordinate ordered. We first prove a deterministic lemma
for any unitary transports.

Let $m$ be the number of vertices of a single cell of widths
between $h$ and $2h$. For each possible root $z$ let $\Pi_z$
be the orthogonal projection onto spinors constant in its transported
frame, and $L$ the positive Neumann operator for the sum of
squared covariant differences on internal edges. Its fibre
dimension $d_0=12$ is fixed. For every $v$ in the cell,
$$
 \frac1m\sum_z \|(I-\Pi_z)v\|^2
 \le\frac1m\sum_{z,y}|U_{zy}v_y-v_z|^2
 \le C_{15}h^2\langle v,Lv\rangle .                              \tag{12}
$$
The first inequality tests a specific constant in the transported
frame. For the second, telescope the path and apply Cauchy–Schwarz
with length at most $8h$. Through a fixed directed edge one has at
most $O(h^5)$ ordered endpoint pairs. Indeed the moving coordinate
allows both endpoint choices, while every other coordinate fixes
one of its endpoint values. Divide by $m\ge h^4$.

Take the spectral projection $F$ of $L$ for eigenvalues below
$\epsilon h^{-2}$. By (12) the mean trace of $F(I-\Pi_z)F$ is
at most $C_{15}\epsilon\operatorname{rank} F$. Since
$\operatorname{rank}\Pi_z=d_0$, we have
$\operatorname{rank} F\le 2d_0$ for $C_{15}\epsilon\le1/2$.
Choose $\epsilon$ smaller so $2d_0 C_{15}\epsilon\le1/4$.
Some root has trace at most $1/4$, whence
$\|(I-\Pi_z)F\|\le1/2$. For $v$ in $\ker\Pi_z$ this gives
$\|Fv\|\le\|v\|/2$ by adjunction. Therefore on that kernel
$$
                 \|v\|^2\le \frac{4h^2}{3\epsilon}\langle v,Lv\rangle .
                                                                    \tag{13}
$$
Use the first eligible root in fixed site order. This is a measurable,
gauge-invariant selection since the finite spectral projections are
Borel and the traces are invariant. No assertion that every root
satisfies (13) is required.

Use these roots on every cell. Test the high-action event using a
**fixed** representative, independent of the chosen root.
Take $R=\lceil x^\rho\rceil$ with $\gamma<\rho<1/4$.
On nonbad cells (13) applies without an intermediate exceptional
set. Equations (6) and (13) give $\|G_1\|\le C_{16}h^2$
by absorption. The conjugation estimate and bad-cell argument of
§4 are unchanged. Thus (3) and (11) hold with the
$q^2\exp(-c_1x^{0.52})$ term omitted. In particular the gamma-trace
example still gives $o(a^2)$ error since $4\gamma<1$.

The root selection does not require a classical continuum
approximation to the gauge field. It does change the mathematical
observation used in (4) and (10). Nor does it authorize omitting a
cell mean whenever there is a failed startup predicate at the
smaller threshold $t$. A proof involving those particular older
observations has to account for that difference. This work does
not provide (4) on the regular cell space, the full renormalized
two-point family, the limits or a mass gap.
