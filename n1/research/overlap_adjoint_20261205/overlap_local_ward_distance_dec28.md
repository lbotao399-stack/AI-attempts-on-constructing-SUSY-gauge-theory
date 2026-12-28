# Separation of the original Ward row from local source columns and single coordinates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **3854b445723dc42df7d2602ccdbc5ff6c3feaca7**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the inputs of the following estimates on the common real trajectory.

* [LocalRead](overlap_local_ward_readings_dec28.md)
  **e90368c5a4c856c79242d5b5336c6ac79f386690**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Mixed](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Block](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Release](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Flags](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Marks](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Hits](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Mask](overlap_equation_surface_dec27.md)
  **dec8a4358d5bcbaa4e84778b59b14ddf8fda793e**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Operators](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Graph](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.

## 1. Two gains on the measured graph

Use exactly the row $U$ of Networks §1, also
allowing the surface row of Mask as in
[the equation estimate](overlap_measured_equation_dec27.md)
**4176abbab4ec5cc80c06d387ef0397be6650cba0**, §4.
Use the fixed period $d$, output level $t$,
centered output and lower history $A$,
graph $D'$ with polynomially many additional
straight intervals and individual links, and
projection onto the invariant output tests
there. All products and slot operators have
the given common history. Put $a=a_N$,
$M=a_0/a$, $m_s=a_0/a_s$, $H_s=M/m_s$
and $y=x_N$ with the running parameter
of Step. The output operators in the
following estimates are exterior multiplications.
Thus no direct elementary deletion is part
of these estimates.

1. Keep a bounded number of prescribed
   microscopic centered coordinates and
   $j$ prescribed multiplications by columns
   of $B_t$ as in Networks. In addition use
   the local rows and local multiplications
   of LocalRead (1), with at least one
   such label. Assume only that all these
   **local** positions have fixed positive
   physical distance from the root support
   of $U$. For the resulting coefficient
   measure $\nu$ on $(D',A)$ in vacuum units,
   $$
       \boxed{\displaystyle
           \|\nu\|_{\rm inv}\le
              C_{\epsilon,t,d}\,a^{1/5} M^{(-5/2+\epsilon)j}.}       \tag{1}
   $$
2. With no such local label, take exactly
   one prescribed microscopic centered
   coordinate at fixed positive physical
   distance from the root support. Take
   $j=0$. Then
   $$
       \boxed{\displaystyle
                      \|\nu\|_{\rm inv}\le C_{t,d}a^{1/2}.}         \tag{2}
   $$

The constants include the margins and
the bounded sets of profiles of the row.
Multipliers independent of the variable
positions of the local rows can be tested
on the original graph. We will also use
(1)–(2) on a polynomial number of fine
windows, with the singlet and outcome
conditions of Networks §2. In that
version require the prescribed coordinates
and column indices to be contracted into
these singlets, and use the whole variation
on $A$. For (2) only the single prescribed
letter is allowed in those windows. The
local directions in (1) remain separate
from the fixed windows.

## 2. A cut with just one distant coordinate

Here is the additional positive estimate for
(2). Fix $0<\tau<1/10$ and set $T=\exp(y^\tau)$.
Let $m_s\ge T$, $s<N$. At a site $o$
with a descendant in the root support
act by one monomial of the projected
operators $E_P$ of Block §3. Its $k$
slots are in a connected cover of $n$
balls at $s$ also containing $o$. The
remaining fine word consists of the one
prescribed coordinate at $v$. We claim
$$
  \frac1{\mathcal Z}\int\|T_{E_P;v,t}\|\,d\mu
       \le C_{t,d} e^{C_0 n} h_s^k 2^{-k} M^{-6/5}.                \tag{3}
$$
Here $h_s$ is the slot weight and the
measure, denominator and exterior output
are those of Mixed §1. All constants
in the cover may be paid by a fixed
release reserve. There are no required
failure events.

First use just centered coordinates at
$s$ within this cover. Enlarge colors in
the complementary factors as in Mixed §2.
In the factor carrying the pair at $v$,
before insertion at $s$ that pair admits
no scalar. Its total cost at level $r\ge s$
is at most $C y^C H_r^{-3+10^{-9}}$ by
Retained (3). Use the single product
variable for the selected pairs of the
$s$ list as in Mixed (3), with the full
normalization there, whether or not the
other factor contains any such pair.
The cover of this variable contains $o$.

Follow the pair at $v$ until the first
connected occurrence involving both
variables. At that exit to a level $r<s$
the following bounds hold at the radii
of Mixed. An occurrence still containing
only $v$ costs at most the preceding
single-variable bound at $r$. An occurrence
using the two variables for the first time
costs in total
$$
                  C y^C H_r^{-3+10^{-9}}
                                e^{-c m_r/b_r}.                    \tag{4}
$$
Indeed $b_r=\lceil(\log x_r)^2\rceil$,
and the distance of the transported $o$
and $v$ is at least $c' m_r-3$ by the
physical margin, including the two block
radii. Keep the joint support even on a
number before removing it. Use the spare
output exponent of Products §4 and Release
§3. At $s\to s-1$ root at the single
new product in Block §2. The term using
the older variable is linear in its hit,
bounded by its incoming total times
a step polynomial. To see this directly,
in each rooted series of ratio at most
$1/2$ choose the first vertex bearing
the older variable and give its added hit
the older total. The factor for the choice
is bounded by
$\sum_{\substack{u\ge1\\\mathrm{series\ orders}}}
 u\,2^{1-u}=4$ in each series after removing
one hit factor. The estimate (4) thus
retains the high-degree bound of Mixed (3)
before the normalization of the product
variable. At subsequent steps use
Products (7) with the two total sums.
The cost for $H_{r+1}$ in place of $H_r$
and the step polynomials is absorbed into
$C y^C$ by Step. When keeping a joint support
with a large incoming cover, include the
reserve in the cover cost $C_0 n$ of
the new variable before normalizing it.

Once joined, the total contracts by Local
§2, with any scalar kept outside. If the
new variable has already exited alone as
a number it multiplies the single pair
calculation. Summing (4) as in LocalRead
(5), and including the no-join cost at
$t$, gives $C_{t,d}y^C M^{-3+10^{-9}}$.
Take the square root and undo the radii
as in Mixed. The other factor is bounded
there with no gain. This proves the
centered version of (3) with
$(h_s/D_0)^k$ in place of $h_s^k 2^{-k}$,
where $D_0$ pays for the paired choices.

Use the coefficient majorants of Block §3
to expand the projected operators. Enlarge
the cover by the displaced paths before
applying (4). In normal ordering **at**
$s$ there are only paired deletions among
these slots, and each remaining adjoint
contributes a column of $B_{t,s}$ on the
left. No prescribed fine letter is removed.
The enlarged cover still contains $o$,
including when all letters at $s$ disappear.
In that case just use the one-pair estimate.
The cost of a deleted or surviving adjoint
and of the kernel sums is paid by the
pre-ratio choice of $D_0$ and the slot
reserve as in Mixed §3. The factor
$y^C M^{-3/2+10^{-9}/2}$ is bounded by
$C M^{-6/5}$. This proves (3).


## 3. Applying the local estimate before summing ancestors

For (1) use the same $s,o$ as in §2.
In addition to the bounded number of
fixed coordinates use the local list.
In this paragraph omit the $j$ prescribed
multiplications. LocalRead (1), version 2,
gives instead of (3)
$$
 \frac1{\mathcal Z}\int\|T_{E_P;I,t}\|\,d\mu
       \le C_{\epsilon,t,d}e^{C_0 n} h_s^k2^{-k}
                                                   a^{4/5-\epsilon}.\tag{5}
$$
Here $I$ denotes the full remaining list,
including the **local** output multiplications.
For this estimate they act after $E_P$.
Indeed use the normal ordering of §2,
keeping them on the exterior output and
moving the new adjoints to its left with
the actual signs. The order of exterior
multiplications changes only a sign.
For a term using no local ordinary centered
row verify the disjointness in LocalRead
as follows. The support of every local
direction transported to $s$ by $B_s$
lies within $C(1+y)$ of its parent by
Networks §3. All these parents have
distance at least $c m_s-3$ from $o$.
Unless an enlarged cover has at least
$c' m_s/b_s$ balls, its centered letters
therefore satisfy that disjointness.
For a longer cover spend one further
exponential unit on the original cover
and on the moves before summing the
numerical majorants, exactly as in
Networks §3. In the resulting bound
$e^{-c' m_s/b_s}$ one may expand all
the local directions at fixed sites
and use Mixed (1) without any parity
gain. The cost of these expansions and
the fixed incidence powers is at most
$C M^C$ and $m_s\ge T$. This proves (5).

To use (5) after Release we must account
also for the order of the multiplications
at the cut. On a term giving an output
hit, the adjoint acts before the regular
projected operator is applied to the
other inserted ket at $s$. Move this
multiplication past that operator as in
Networks §3. A deletion of one such
multiplication involving a local direction
requires exactly the long cover just
estimated, now also allowing the full
site sums. A deletion involving a prescribed
multiplication has the long-cover estimate
of Networks at eligible sites. For the
remaining terms the multiplications are
those of (5), with the $j$ other columns
now those of $B_t$ at prescribed fine
coordinates. They cost $C_{\epsilon,t}
M^{(-5/2+\epsilon)j}$ by Retained (7)
in the absolute estimate. In particular
no hypothesis about directions of a
small **operator norm** for the local
row $F C^{-1}B_t^T$ is made.

## 4. Summation with the flags

First use the window assertion of Networks
§2. The first eligibility test of Release
§4 uses the centers of these fixed windows,
including all the prescribed slots, and
**does not** use the positions summed in
the local directions. Take $m_r\ge T$ and
the distance threshold $T$ there. For any
site with a descendant in the root support
the omitted local positions and their
stencils are in fact at distance greater
than $T$ in site units once $m_r\ge C T$
with $C$ depending only on the margin.
Use $C T$ for the threshold on $m_r$,
keeping $T$ for the distance in all tests.
The count of first eligible sites is then
at most $C(1+y)^C T^4 L_r^4$ at each level,
where $L_r=a_{r-1}/a_r$. The number of
never eligible leaves is at most
$C(1+y)^C T^4$.

For each first eligible site at $r$ apply
Release (5), with the full descendants
of each site at $s\ge r$ summed before
taking any bound. The terms released
at $s<N$ have replacement error at most
$C M^C e^{-y^2}$ in total. To see this,
first expand the local directions by site
and include them as additional singlet
windows when applying Networks (2).
The number of choices and absolute
weights cost at most a fixed power of
$M$. This argument does not count a
fixed slot of $U$ as an extra center.
A site with no contributing descendant
can be omitted. The regular operator
after replacement is independent of
all summed local positions. So are
the outcome tests, the choices of
the fixed windows, the eligibility
restrictions and every inspection on
this chain. Consequently the local
directions can now be summed on the
original history, with their deterministic
site profiles intact. No position-dependent
test of the resulting local summands is
allowed in this operation.

Use two ranges, with $\gamma=1/100$.
When $m_s/m_r\le M^\gamma$, drop the
failure and clean tests in the absolute
estimate on these histories. Sum (3)
or (5) against Release (2), including
the last paragraph of §3. At $s=N$,
on a last all-failed term or never
eligible leaf, use the original site
cost $C_\delta M^{1/2}e^{C_\delta y^\delta}$
after truncation. The remaining slots
of the row are either one or three
prescribed fine coordinates. For (1)
use LocalRead (1) directly, with the
$j$ multiplications bounded as above.
For (2) the centered coordinate at
$v$ has distance at least $c/a$ from
all remaining slots, including their
$C(1+y^2)$ displacements. Retained (1)
gives its gain $C y^C M^{-3/2+10^{-9}}$.
The other fine slots cost at most a
fixed power of $y$. Thus the per-site
bounds in this entire range apart from
the $j$ column factors are
$$
   C_{\epsilon,t,d}M^{1/2+\epsilon}
          \begin{cases}
               a^{4/5}&\text{in (1)},\\
               M^{-6/5}&\text{in (2)} .
          \end{cases}                                               \tag{6}
$$
The number of descendants per first
eligible site per level is at most
$M^{4\gamma}$. Summing all first sites
and the $C y$ levels costs at most
$C_{\epsilon}M^{4\gamma+\epsilon}$
by Step (3). The two net powers in
$a$ before the arbitrarily small losses
are $13/50$ and $33/50$.

When $m_s/m_r>M^\gamma$ expand the
local rows by sites also in the absolute
bound. Use the inspection gain of Mixed
(2) as in Networks (4), or its microscopic
version in Release §4 on the last
all-failed term. The levels in
$[r,s)$ with $m_l\ge m_s M^{-\gamma/2}$
include at least $c y/(1+\log(1+\log\log y))$
failures by Step (3). They have
$x_l\ge c' y$. Hence the product of gains
is smaller than any power of $a$ by
Flags (1), even after all site counts
and reciprocal column factors. The
original truncation errors use Force
§2 and Hits §2 with the full polynomial
cost of the added directions. This proves
(1)–(2) on the windows.

Finally apply the graph reductions of
Networks §4 on the original expression,
expanding local positions only for the
errors and the finite rotations. Every
local term is a singlet, including the
rotation induced on an output multiplication.
Independent component rotations therefore
apply to the same components formed from
the prescribed coordinates and graph alone.
The extra local stencils do not need to
be included in these components. A free
stretch still admits the bond selections
of Source §2 after avoiding the bounded
number of fixed-size local stencils and
the first-column windows. A local sum
placed on the measured graph as an
additional observation would not have
this property. After the removals, each
finite partition of the remaining short
pieces and its rotated singlet outcomes
is independent of the local positions.
Thus §4 applies before taking the variation,
with the same limit over partitions as
in Networks. This proves the two claims.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
