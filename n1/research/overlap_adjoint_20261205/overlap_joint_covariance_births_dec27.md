# Recovering the shared ordinary noise at displaced cells

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.

* [Graph §§1–4, (1)](overlap_joint_covariance_graph_dec27.md)
  **94b7a370eb5b569bb98d6f5b590e25df6b9037e5**.
* [Cells §§1–4, (1)–(5)](overlap_joint_covariance_cells_dec27.md)
  **c97997802f0e42f8f3f861d6c1ad1acb042ef834**.
* [Rays and graph conventions](overlap_radial_target_dec23.md)
  **fe62ebd99083b63c2e4155ee54bd737d0ebcec7b**.
* [Spatial test §2](overlap_slice_target_dec23.md)
  **ac920b7f11814c6c1ee7133805c94b1ae757c1d0**.
* [Mixed entries §§1–4, (1)–(6)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Tree coordinates §1](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Table §§1–4, (1)–(3)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Grid halves §§1–4, (3)–(7)](overlap_joint_schedule_halves_dec26.md)
  **9488b30ffc1686bfc4ad72498be5cf0289237307**.
* [Offsets §§1–4, (4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.

## 1. An independent direction at a fixed cell

In Cells (1) the mixed entry uses the mean
part of the ordinary field. We now give the
remaining ordinary entry, on the same graph
and the same labels. Work at fixed refinement
$l$ before taking the two limits of Cells (5).
Write $v_l=3^{-l}/32$ for the small displaced
cell width, and $a$ for the microscopic spacing.

At any one positive width $w$ on the original
grid take a cell $B$ and constant spin-color
data there. In the notation of Mixed entries
(1) and Tree coordinates (1), take the difference
of the actual noisy ordinary field and the
actual mean on this cell. Its vector of
coordinates is
$$
       w^{5/2}\big(\chi_k-h^{-1/2}Q_h\lambda\big)_B ,
              \qquad h=w/a=3^k .                                   \tag{1}
$$
Here $Q_h$ is the original signed coisometry,
$\lambda$ the microscopic letter and $\chi_k$
the ordinary field with its common births.
Use these same slots, without introducing any
new random variables.

For finitely many such cells of the **same**
width $w$, the skew matrix in the ordinary
source exponent for (1) is diagonal in the
cell label, with spin and color block
$$
                    \frac{w^4(w-a)}{2}\,C^{-1}\otimes 1_3          \tag{2}
$$
in source order. Indeed Mixed entries (2)
uses the full $w^2 Q_h^T$ in each column before
its ordinary factor. The common births have
multiplier $a(h-1)/2$. On equal cells the paths
cancel and $Q_h Q_h^T$ is the identity, while
disjoint cells have disjoint fine sites. In
the difference the mean cancels identically.
The actual ordinary-ordinary multiplier in
the exponential has the skew matrix (2) and
the additional usual factor $1/2$ in the
quadratic exponent. It has no equation entry
or term with a noiseless row. This cancellation
is an undivided polynomial identity of Mixed
entries, before division by the vacuum.
In the joint experiment the same conclusion
follows by the linear combination on the
limiting Table, also beside the higher
physical marks by Fixed limit (1).
Equation (2) tends at fixed $w$ to
$w^5 C^{-1}\otimes 1_3/2$.

## 2. Localization and color transport

Use the ordered positive widths
$u_k=3^k/32$, now with $-l\le k\le l$ a
physical width index. Write
$$
      \delta_{-l}=u_{-l},\qquad
      \delta_k=u_k-u_{k-1}\quad(-l<k\le l).
$$
For each displaced small cell $A$ and
each such $k$ choose a distinct original
cell $B(A,k)$ of one common width $w_l$
strictly inside $A$. This is possible
simultaneously: inscribe in each $A$ a
ball of radius $v_l/4$. It contains a cube
parallel to the original grid of side $v_l/5$.
At width $w_l=3^{-m_l}/32$ with $m_l$
sufficiently large, even after discarding
two grid layers on each face, at least $2l+1$
whole cells fit. These can be chosen with
room for their adjacent positive grid edges
and plaquettes. The same $w_l$ works for
all $A$ because this is a bound independent
of offsets. The choice can be made on the
infinite lifted grid, then restricted to the
compact test regions. Thus every fixed list
eventually has the required widths and supports.

We need a common orthogonal map from the
color frame of $B(A,k)$ to the frame of
the displaced lower vertex of $A$ in Graph
(1). These vertices may even use different
rounding conventions. The following construction
uses only bounded Borel functions of admitted
fundamental products.

* At the corner of $B(A,k)$ take the two
  fundamental grid plaquette loops in the
  original positive $12,13$ planes at width
  $w_l$. Extract their real adjoint columns
  as in Spatial test §2 and form the ordered
  orthonormal frame there, with oriented
  normal and zero on rank loss.
* At the polygon vertex assigned to $A$ take
  two small triangular polygon loops based
  there, otherwise disjoint from each other,
  within the small cell up to the displacement
  in Graph (1). Take the same frame from them.
  These are fixed paths at this $l$.

Each pair of loops has independent Haar
products under its own marginal of the
joint graph law. In the grid case condition
on the common edge and use a private edge
in each loop. The polygon case uses private
intervals in Graph §2. For the actual grid
and additional polygons together use Fixed
limit §3 on their union, including all
endpoints at ties. The marginal statements
hold even if other arguments read the same
edges. The real adjoint columns of a pair
of independent fundamental Haar products
are nonzero and nonparallel almost surely,
since their directions have uniform spherical
law. Rank failure is therefore null under
the limiting Haar law. The zero convention
is kept in every test. No bound on an inverse
singular value is used. Multiplying by other
bounded graph entries and integrating out
unused arguments preserves these null sets.

Use the frame matrix at the polygon vertex
times the transpose of the one at the original
cell corner, denoting the resulting map by
$S_{A,k}$. This map transforms at its ends
by the actual adjoint rotations. It is
orthogonal almost surely in the joint graph
law. In particular no identification of the
two site frames or new link through a
one-bond time tie is required.

## 3. The original common-width formula

Take a noisy label $i$ at a fixed width
$u_i$ with its constant data $f_i$ on
one displaced cell. At each $A$ inside
that cell let $L_{i,A}$ in this section
be the adjoint transport **from the corner
of $A$** to the corner of $i$ on the
descending tree in reverse. This is the
part after the initial segment in Cells §2.
Use the polygon graph of Cells, including
all fixed observations. To the ordinary
mean of Cells add the following linear
combination of (1). For each $A$ and
each $k$ with $u_k\le u_i$, test (1)
at $B(A,k)$ against the column
$$
   \left(\frac{v_l^4\,\delta_k}{w_l^5}\right)^{1/2}
                    S_{A,k}^T L_{i,A}^T f_i .                       \tag{3}
$$
Use the same difference (1) whenever
the pair $(A,k)$ is repeated. Include no
such terms for a noiseless physical mean.
The factors in (3) are test coefficients
in the original coordinates. Indeed the
sum of squared costs of the noisy part
in the second budget of Mixed entries (1)
for unitary transports is exactly
$$
 \sum_{\substack{A\ \text{inside the cell of }i\\\mathrm{cells}}}
 \sum_{\substack{-l\le k\le l,\ u_k\le u_i\\\mathrm{widths}}}
                 v_l^4\delta_k |f_i|^2
                         =u_i^5 |f_i|^2 .
$$
Only finiteness at fixed $l$ is needed
for the separate first budgets of the
two cancelling terms. No estimate uniform
in $l$ for those budgets is being used.

In the limiting exponent for (3) and the
corresponding expression for $j$, (2)
leaves only common $(A,k)$. Pointwise
outside the null sets just described the
pair matrix on the shared indices gives
$$
 \begin{aligned}
    &\sum_{\substack{A\ \text{in both cells}\\\mathrm{cells}}}
     \sum_{\substack{-l\le k\le l,\ u_k\le\min(u_i,u_j)\\\mathrm{widths}}}
      \frac{v_l^4\delta_k}{2}
      f_i^T C^{-1} L_{i,A} S_{A,k}
                      S_{A,k}^T L_{j,A}^T f_j\\
    &\hspace{14mm}=
         \frac{\min(u_i,u_j)}2
           \int_{\text{intersection}} f_i^T C^{-1}Q_{ij} f_j\,d^4x .
 \end{aligned}                                                       \tag{4}
$$
Here $Q_{ij}$ is the same tree connector
as in Cells (1). The two transports multiply
to $Q_{ij}$ because the smaller original cell
is a descendant of the larger whenever the
intersection has positive volume. The sum of
the common increments is exactly the minimum
since the first increment includes everything
through $u_{-l}$. No diagonalization after
averaging the connectors was used. This proves
the skew entry for every ordered width pair,
including equal widths, different tags on
the same cell and arbitrary reused arguments.
It gives the required physical factor
$\min(u_i,u_j)/2$ at all sufficiently large
$l$ after the two selected limits.

## 4. Compatibility

The exponent including (4) is computed on
the same graph as Cells (3), with a common
ordered list of sources for equations, means
and ordinary coordinates. In (1) all mean
parts cancel also against the ray rows of
Cells by linearity. The additional original
grid and polygon frame arguments disappear
by $S_{A,k}S_{A,k}^T=1$ before projecting
onto the named graph. Hence at every fixed
degree the multiplication and limiting
argument of Cells §4 is unchanged. In
particular its $C v_l$ bound on the error
in the **limiting coefficient** for the
mean part still applies, with a constant
depending on the original fixed list.
The noise term for an original shrinking
width has zero limit by Fixed limit §3
and has no contribution to (3)–(4).
Restriction to fewer input labels keeps
the same matrix entries.

Within disjoint open halves, the cells,
frames and polygon segments for this
calculation can be confined to the respective
sides for large $l$. The reflected products
use the image adjoint convention of Grid
halves and Offsets. Their entries after
frame cancellation are the reflected
connectors with the original spin factors.
In particular the positive square roots in
(3) introduce no extra reflection phase.
This proof gives a representation of the
transported **limiting** fixed-width noise
by the original measured source family.
It does not assert equality of differently
embedded blocking maps at finite cutoff,
or independence of noise for overlapping
cells in the original prescription.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
