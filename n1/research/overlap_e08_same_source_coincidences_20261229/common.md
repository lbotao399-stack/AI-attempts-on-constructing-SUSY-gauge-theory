# A simultaneous clean level for the full product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. What has to be estimated

Use [Test](test.md) with no separation
between **any** of the physical labels
in $L$. At the microscopic end include
the window outcomes, the bounded list
of fine coordinates and $j$ specified
output multiplications of
[Integration §1](../overlap_adjoint_20261205/overlap_breaking_multiple_release_dec28.md).
Window counts and radii can be fixed powers
of $y$. Include the restricted frames of
[Frames §2](../overlap_adjoint_20261205/overlap_breaking_multiple_sites_dec28.md),
so nongauge-invariant output tests are
allowed. The supports of the physical
arguments have a fixed positive physical
gap from these windows, the fine coordinates
and the adjoints for the multiplications.
There is no such requirement on
observations at $t$ and below.

**Proposition.** On fixed smooth test
balls, for every $\delta,\epsilon>0$, with
the Hilbert norm of the entire exterior
coefficient, the variation on the window
outcomes and $A$ is bounded by
$$
        C_{\delta,\epsilon}
           \exp(C_{\delta,\epsilon} y^\delta)
                     M^{(-5/2+\epsilon)j}.                         \tag{1}
$$
This uses $[L]_N$ of Test **with** its
physical subtractions. It also applies
to the current slots alone and to any
of the intermediate basis lists of
[Several §§2–5](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md)
with bounded coefficients. For an empty
list use the window bound of Integration
with no groups.

The usual first-clean argument on separate
insertions does not suffice here. On
intersecting supports a connected term of
two such groups need not have a long cover.
We keep the **whole physical list** as
one group. There is one successful level
for it. For failure estimates there are
only finitely many boxes at any one
inspection. In particular no inspection
of an entire fine period is made.

## 2. Smooth refinements

Take $\tau<\min(1,\delta)$ and let $r$
be the first level with $m_r\ge T=\exp(y^\tau)$.
Eventually this exceeds $t$ and every
physical reference level, and $r<N$.
Use the powers in Integration §§2–3.
First take the small source radius
$\exp(-y^P)$ with $P>2$ large enough for
the window data. Then take an inspection
radius $R=\lceil y^K\rceil$, with $K>P+5$
plus the window count power, enlarged by
a fixed amount for the covers below.
The polynomial distance $D$ from external
windows can be fixed as large as needed
after $R$. The fixed physical gap gives
distance $\ge c m_l>D$ in units of every
level $l\ge r$, after accounting for all
roundings and the windows.

Begin with tensor tests, using the compact
smooth expansion of Test for general joint
tests. At level $r$ split each profile by
a smooth partition of unity of boxes of
side $C a_r$. One construction takes
integer translates of a nonnegative
smooth bump positive on the centered
unit box and supported on the doubled
box, divided by their sum, then rescales
and periodizes. Use the lifted spin
profile on each sheet. At each level
$l\ge r$ inspect the union $D_l$ of
balls of radius $R$ about the at most
$p=|L|$ current box centers in level
units. Zero tests may be omitted. For
a nonzero tuple every box meets its
original support. Let $F_l$ be the
indicator of **any** flag in this union
on the actual field at $l$, as in
[Flags §1](../overlap_adjoint_20261205/overlap_reconstruction_flags_dec27.md).
Use $1=(1-F_l)+F_l$ on this tuple.

* On $1-F_l$ stop at $s=l$.
* On $F_l$ refine **every** test by the
  analogous partition at $l+1$, retaining
  $F_l$ as a factor. Iterate. If the
  refinement reaches $N$, use $s=N$ and
  no success test.

For fixed choices the sets $D_l$ are
deterministic unions of polynomial size
in $y$. A history can enter several tuples.
The equality here is by linearity of the
*evaluated normalized physical coefficient*
on the original histories. Each split takes
place in the independent profile arguments,
before taking any derivative or contact,
including derivatives in numerical terms.
Thus it is exact also on intersecting
boxes and coincidences. For example
$\sum_i\partial^2(\psi_i f)=\partial^2 f$
also contains $2\sum_i\psi_i'\partial f$
and $\sum_i\psi_i'' f$, which vanish only
in the sum. This procedure does not
differentiate a sharp ancestor indicator.

There are at most $C m_r^{4p}$ first
tuples and $C_p L_{l+1}^{4p}$ overlapping
refinements at a subsequent step, with
$L_{l+1}=m_{l+1}/m_l$. For any fixed
test order $b$, derivatives of the
product of the partitions through $s$
cost at most $C_b m_s^b$ per argument.
Indeed an order $k$ derivative at $l$
costs $C_k m_l^k$, undifferentiated
factors are at most one, at most $b$
factors are differentiated, and
$\sum_{r\le l\le s}m_l\le 3m_s/2$.
These estimates include the very last
microscopic refinement. Central differences
can be bounded by the corresponding
derivatives. The extra physical support
from fixed shifts at level $N$ lies in
a bounded enlargement of the current
boxes at $s$.

## 3. The pure coefficient at a successful cut

Write $G_s(B)$ for the pure physical
increment of a nonempty sublist $B$ on
the refined profiles, including all
placements. For the six parts and
either equation first use the ordered
decomposition of Rows (3) in Test,
including **both** rooted summations by
parts there. Do this on the actual refined
profiles, before any estimates. Their
zero full sums apply to those smooth
profiles, even when the derivative
falls on a partition function. In
particular there is no claim that a
sum over a proper descendant set is
zero. For each basis list the starting
field terms are exactly Products (3)–(4)
and Several (2)–(3). Hence their ordinary
transport down to $s$ gives the **same**
$G_s(B)$ as those recursions. The
nonlinear parts use all physical
sublists. They are not discarded.
The array with all other marks suppressed
is computed on the same unmarked fit.

Denote the full extracted scalar on
$l+1\to l$ by $W_l(B)$, summed over
anchors, and its prescribed local
subtraction by $C_l(B)$. Include the
signed change $\Delta(B)$ from averaging
the scalar subtractions over translations.
In particular $C_l=W_l$ before that
averaging for a single physical field.
Set $C_l=0$ in the negative-weight
multiple case. Odd scalars vanish. At
the cut, the scalar in the pure exponent
is exactly
$$
 S_s(B)=\sum_{s\le l<N}\big(W_l(B)-C_l(B)\big)
          -\sum_{0\le l<s}C_l(B)+\Delta(B).                         \tag{2}
$$
The first sum is the remainder of the
steps already made. The negative second
sum remains because **all** numerical
subtractions were present at the start.
Neither the first extracted scalar nor
the total bare subtraction can in general
be bounded by the price of a release.

There is an $A_0<\infty$ depending on
the fixed list and test orders such that
$$
  |S_s(B)|+
  \sum_o \big\|G_s^o(B)\big\|_{\rm reg,pack}
                        \le C m_s^{A_0}                            \tag{3}
$$
also with the final cover reserve of
Integration. Here and below constants
can depend on the fixed period.

1. Use Products (6), Several (4) per root
   with the fixed normalization of the
   input seminorms in §2. Discard the
   extra gain on a difference. There are
   at most $C m_s^4$ roots. The reserve
   is obtained on the last step into $s$,
   keeping the usual input reserve as in
   [Release §2](../overlap_adjoint_20261205/overlap_reconstruction_release_dec27.md).
   At the initial raw push use
   [Startup §§2–4](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md)
   including shared failed faces. This
   proves the bound for the increments.
2. The first sum of (2) is bounded by
   the test loss times
   $C\sum_{l\ge s}m_l^{-9/10}$ by Products
   (8)–(9) and Several (5). At $l<s$
   use the full Taylor cost before
   cancellation. As in Products §5
   the Taylor polynomial on each
   support costs a fixed power of
   one plus the cover size, besides
   the same seminorm loss. The spare
   cover pays this power and each
   level costs at most $C m_l^{A_1}$
   before the test loss, by the root
   count and those scalar estimates.
   Sum with $A_1>0$.
3. For $\Delta$ use the scalar correction
   of Translations (5) and Several §4
   on the whole profiles **at $N$**.
   The logarithm there is a finite
   polynomial of the physical coefficients
   on sublists with constant term one
   before the logarithm. The fixed lower
   estimates on all translated tests in
   the enlarged box give at most the
   price $C m_s^{A_2}$. This is a
   deterministic scalar, independent
   of the windows. There is no logarithm
   of a measured coefficient.

These estimates are on the actual
combined increments or scalar differences.
The exponents $A_i$ are fixed before the
level choices. They do not contain an
additional power of $M$.

## 4. Comparing on the one history

For a success at $s$ keep $1-F_s$
and the earlier, strictly **coarser**
failures. At this cut replace the
physical insertions by the coefficient
in the exponential of their pure regular
increments and (2), acting on the ket
with those insertions absent. Keep covers
through $c_0 R/b_s$ for the regular
increments, with a small enough fixed
$c_0>0$ and $b_s=\lceil(\log x_s)^2\rceil$.
The error after the remaining integrations
to $t$ in variation is at most $C e^{-c y^2}$
per tuple. Here are details of this use of
Integration §3.

* Give separate square-zero variables
  to the $p$ individual physical labels.
  Use the small radii of §2 also on
  multipoint vertices. A vertex with
  physical set $B$ carries all those
  radii. At the initial push even the
  **absolute** costs of all physical
  factors, position sums, differences
  and local coefficients are at most
  a fixed power of $M$ besides the
  held-window allowance of Release §3.
  For local terms use Local (4)–(5)
  of Test and the bare lifts of Products.
  For force and chain terms use
  Integration §2 with Startup. In
  particular at a shared face use only
  one density factor and the logarithmic
  force powers there. The untruncated
  pure increments use the original
  weighted face rules. Truncations
  through $y^2$ blocks and at face
  logarithm $-y^2$ are sufficient for
  absolute errors and last leaves.
  Increase $P$ for the held Borel
  arguments as in Release §3.
* Up to the cut there are no finer
  inspections of the physical group.
  A connected increment or newly
  extracted scalar using any physical
  and window label has a representative
  from each, with distance in its own
  level units at least $c m_l$ at
  $l\ge s$. This uses the cover
  propagation of Release §3 with the
  **original** profile positions, as
  also in Products (10). Bare multi-label
  field terms still have one common
  site in that support, or its fixed
  profile shifts. In this comparison
  use the exact forward recursion of
  Products (5) on the evaluated inputs.
  One need not localize the upward
  numerical solution in its construction
  variables. Retain the support at the
  step of scalar extraction. Previously
  extracted disjoint numbers multiply
  outside, including the original
  numerical counterterms. There is
  no deletion of such products.
* Spend the spare cover for every mixed
  entry of that kind. At $s$ also remove
  pure physical long regular terms.
  An exceptional entry involving physical
  labels has an assigned flag. If this flag
  is in $D_s$ its packing contribution
  vanishes on the clean test by Flags (3).
  Otherwise its cover reaches from an
  enlarged profile box to outside its
  inspection ball and costs at least
  $cR/b_s$. Make the deletions in the
  small-radius sum, respecting the grouped
  short scalar zeros, color symmetries and
  output support conventions of
  Integration §3. The error in this sum
  is at most
  $C y^C(e^{-c D/b_N}+e^{-c R/b_N})$.
  The difference estimate Flags (2),
  with the late range as in
  [Mixed §1](../overlap_adjoint_20261205/overlap_reconstruction_windows_dec27.md),
  propagates it through the remaining
  integrations. This still beats the
  cost of undoing all radii
  $\exp((p+C y^B)y^P)$ with $B$ the
  original window count power. For
  restricted frames use the no-gain
  mixed estimate of Frames §§2–3.
  No open color is used to infer a
  singlet gain.
* With these deletions the remaining
  regular entries bearing physical
  labels have their pure values. In
  the even source algebra their full
  exponential, with the numbers (2),
  factors out of the remaining regular
  exponential and admissible packing
  at that cut. By
  [Integrand (1)](../overlap_adjoint_20261205/overlap_occupied_integrand_dec24.md)
  evaluation in the projected excitations
  respects this product. At fixed cut
  arguments it is a linear action on
  the **one** conditional ket. Setting
  the physical labels to zero before
  integrating gives precisely the
  complementary history with the windows.
  Hence one can restore the original
  window functions on this history.
  This is valid also at a zero vacuum
  coordinate.

The coefficient acting at $s$ is thus
a fixed partition sum of regular blocks
and numbers, with a common price
$C m_s^A$ by (3). The degree and cover
of each surviving monomial are polynomial
in $y$, by the finite exterior dimension
per site and the cover restriction.
All are supported near the union of the
inspected boxes. A scalar is a zero-degree
factor. For $s=N$ use the absolute
last-leaf argument instead, with all
the preceding failures. Even the full
raw price then fits $C m_s^A$.
[Actions](actions.md) gives the simultaneous
absolute estimate including coinciding
blocks, and sums the refinements to
prove (1).
