# A common pair prescription for transported physical Wilson curvatures

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at E07, E10, E12, D02 and D03. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.
The spacetime readings on this branch are at
**3ac0cfb5c8db0c3bccabff36fc9de9412d4f3ce2**.

## 1. The added fields and tests

Use the [common family, observations and insertions](wilson_spacetime_readings_dec22.md)
with the same $a,N,L_1,m,g,b$, thermal signs, charge division,
original $Z_1$, ordered equation subtraction and full gauge
Fourier norm $\mathcal A_s$. When terminal gauge products are
observed impose also $b\ge a^{-1/2}$, which includes $b=3^j$
eventually. With no gauge observations allow every $b$ there.

Add $r\ge1$ original clovers of
[the four-leaf prescription (4)](../stage30_20261124/wilson/ward/current_and_ward.md),
with **one** adjoint color transported to the root at each center,
using exactly the same paths as for the equation and ordinary
fields. Include all planes, orientations and products at coincidences.
For a center $u$ in fine units, the site weight including the
insertion is
$$
             \frac{a^2}{g}
          \operatorname{Ad}(U_{{\rm root}\leftarrow u})F_{\mu\nu}(u).
                                                                    \tag{1}
$$
This is the $a^4$ volume factor times $a^{-2}F_{\mu\nu}/g$ in
the transported frame. The smooth joint test, with components for
all free indices, has the seminorm $\mathcal T$ of the readings,
including its curvature arguments. Deterministic covectors may
also be kept fixed at the original sites as in that proof.
We use the same front choices, including absence of a front,
and the same bounded local spectators $O$. Our estimates concern
a prescribed extension to collisions for these transported
sources. The unmodified densities will be stated separately.

## 2. Counterterms before assigning the equations

Use $H_0=\beta^{5/2}$ of
[the spacetime forest](wilson_spacetime_forest_dec22.md).
Use only pairs of external positions of the following three types:
clover–clover, clover–ordinary or clover–equation. The ordinary
and equation labels here are the original $l$ and $k$ labels.
There are no edges to the front or to $O$. Require the two
positions to have the same cell and tree distance at most $H_0$
in **fine** steps. This criterion depends only on the positions
at which the original fields are evaluated.

For each permitted pair put the first-order Taylor polynomial
of the test in the clover argument at the other argument.
In detail if that clover is at $u$ and its partner at $v$,
replace the test by
$$
   \left[\Phi+
      a(u-v)\cdot\partial_{X_u}\Phi\right]_{X_u=X_v},
          \qquad X_v=av .                                         \tag{2}
$$
The vector difference uses the common cell lift and the dot
uses the ordinary pairing with the test derivative. For two
clovers use half the sum of the two choices of direction.
Write $P_{ij}$ for this operation on the pair of labels $i,j$.
For disjoint pairs the operations commute, with derivatives
taken in independent test arguments. At the original tuple use
$$
     \boxed{\displaystyle
       \Phi^{\rm sub}=
        \sum_{\mathcal M\ {\rm disjoint\ permitted\ pairs}}
                   (-1)^{|\mathcal M|}
                   \left(\prod_{\{i,j\}\in\mathcal M}P_{ij}\right)
                            \Phi .}                                \tag{3}
$$
The empty choice is $\Phi$. No field or covector, including one
in the equation counterterm, is moved. All site sums are over the
original regulators. In particular (3) is independent of the
partner choices made later by Berezin contraction. Use the same
operation on the coefficients of the original equation subtraction
as on the other coefficients. All terms retain the original ordering
of the odd slots.

Each summand other than the empty choice uses test values and
derivatives on specified diagonals. It is a distribution supported
there. Along each prescribed pair only the common transport is
long: the product of the two adjoint transports can be written
with a common outside transport from $v$ in both slots and a
transport from $u$ to $v$ in the first slot. Indeed their shared
prefix cancels on that relative path. The inside operator is
supported within $H_0+O(1)$ fine steps of $v$, of physical
radius tending to zero. There is no fitted coefficient or
division by a vacuum at particular links. The pair rule uses
no other probe and is symmetric in like labels, so it respects
graded exchange and restriction of source lists. It leaves
every test supported away from these diagonals unchanged.
It leaves the entire calculation with $r=0$ unchanged.

At fixed order the resulting weights are bounded by
$C\mathcal T(\Phi)$. In fact it suffices to use the separated
Fourier modes of readings §2 with at most two derivatives per
curvature argument, one per other differentiated argument.
The shell sum with weight $(1+|\nu|)^2$ against
$(1+|\nu|)^{-8}$ is finite in four dimensions. All evaluated
positions lie in a box enlarged by $aH_0$ whenever the term
is nonzero. For a permitted pair sharing no vertex with any
other permitted pair, (3) has the factor $1-P_{ij}$.
By Taylor's formula it therefore costs the additional
$$
                              C a^2 H_0^2 .                         \tag{4}
$$
This uses the second derivative in just one of the two variables
at a time. The front remains separate for every mode including
when its derivative is used. At summed ordinary contacts first
perform the Taylor operations on the independent test variables,
then specialize to the actual lattice tuple. In particular no
derivative in (2) is a derivative along a forced diagonal.

## 3. Placements which really need the subtraction

Apply the [ordered contact (2)](wilson_spacetime_readings_dec22.md)
with the same $q,h,p$. Here $p=l-k+q+h$ counts the unpaired
ordinary fields. Preserve entire covariant tensors and the
Fourier projections as in that proof. For the following count
the number of occurrences is $p+h+q+r$. A clover adds one
triplet and bounded local polynomials after removal of (1)'s
scalar. For $q=0$ the free front, when present, will be treated
separately and does not belong to this graph.

Use the short part of spacetime forest §§3–4. The other part is
smaller than all fixed powers by the same estimates. Keep fixed
the $h$ assigned spectator locations and the already paired
ordinary contacts. For $q\ge2$ choose the front anchor first at
cost $C a^{-4}$ and fix the $q$ offsets. For $q=1$ the single
assigned position determines that anchor. The numbers of
independently moving occurrences in the graph are thus
$$
       m_0=p+r+\mathbf1_{\{q=1\}} .
$$
Write $u_0$ for the number of components containing moving
occurrences and **no** fixed occurrence. Put $e=m_0-2u_0$.
Then $e\ge0$, and the placement cost apart from the separate
anchor at $q\ge2$ is at most
$$
                             C\beta^D a^{-4u_0}.                    \tag{5}
$$
Indeed every mobile component has at least two occurrences, by
the projected tree rule. The free positions determining it have
at most $C a^{-4}$ choices for one of them and
$C(1+H_0)^4$ for each remaining one. A component with fixed
data needs no free choice. This argument does not require
independence of the position restrictions. At $q=0,h=1$
one has $e\ge1$, since the one fixed occurrence needs a partner.

When $e=0$, every moving occurrence belongs to a mobile pair.
Since $r\ge1$ at least one of the pairs contains a clover.
Except on tuples with cost in (5) reduced by a factor
$C\beta^{D'}a^2$, this gives the gain (4). Here are the
placements to be excepted.

* If two mobile pairs come within $H_0$ in lattice distance,
  choose one position of the second within $3H_0$ of the first
  reference. The second free count is replaced by a polynomial
  in $1+H_0$, gaining $a^4$ up to such factors. The same gain
  holds if a mobile pair comes within $H_0$ of any fixed label,
  including a removed ordinary contact, or of the fixed anchor
  and its offsets when $q\ge2$.
* A short pair in different cells uses an identified terminal
  root. A first position is then within $H_0$ of a root.
  There are at most $C(1+1/(ab))^4\le C' a^{-4} b^{-4}$
  candidate roots near the fixed support. This replaces its
  free count by $C a^{-4}b^{-4}(1+H_0)^4$. Since
  $b^{-4}\le a^2$ with observations, it gives the stated gain.
  Without them no such pair occurs.

Otherwise the pair lies on a single cell tree. Indeed any
different simple path between two sites of the same cell via
other cells must pass through two distinct roots. Its length
would be at least $b$ when there are observations. With none,
the path is unique. Hence the tree distance of that pair is
at most $H_0$. No other allowed partner can meet this pair,
including at a coordinate already assigned to an ordinary
contact. Thus (4) applies on the original list. This proves
the joint gain $a^2$ up to a fixed power of $\beta$ whenever
$e=0$. The estimate is after integrating each signed term and
summing its Fourier entries. Only the Taylor identity on a
fixed tuple was used before the signed integral.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
