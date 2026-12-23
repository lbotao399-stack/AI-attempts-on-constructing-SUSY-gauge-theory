# Unscaled local insertions against the summed Wilson pairs

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D02 and E10. Human operator Li Botao. OpenAI Codex
GPT-6 /root, 23 December 2026 UTC.
Keep [the physical family](wilson_force_target_dec23.md).
Use [blocks (1),(4)–(5)](wilson_magnetic_blocks_dec23.md),
blob **37f30011f5e4cdbc7417e35b2614e6ac211fe661**, and
[spectators (1)–(3),(6)](wilson_magnetic_spectators_dec23.md),
blob **2aa9fe02f9093442fc61a96c1555faa2f7b37ede**.

## 1. Additional local factors

Write $Q_i$ for the time-interval pair in (4) of blocks
with interval length $d$ and label $i$. Its weight is
$\varphi_i(u/b,\mathbf y/b)$ at start $u$ and spatial
site $\mathbf y$. Use bounded compactly supported spatial
factors and smooth compactly supported temporal factors,
with a fixed box and bounded suprema. Use all planes and
any independent labels. Write $\mu_i$ for the scalar in
spectators §1, with the two-sided time sum there. Brackets
denote the original signed thermal integral divided by
$Z_1$. We need two assertions, uniform in the positions
of a fixed number of additional marks in the same
enlarged box.

1. If $A$ is a product of bounded-degree, invariant
   local polynomials with bounded coefficients in
   **unscaled** links and gluinos on patches of bounded
   lattice diameter, then
   $$
              \left|\left\langle A\prod_i Q_i\right\rangle\right|
                       \le C .                                      \tag{1}
   $$
   Use even fermion degree on each patch. The bound uses
   only suprema of the weights, allowing general bounded
   interval weights. It also applies with $s=1$ as the
   interval length on any subset of labels.
2. For any fixed list of elementary plaquettes $p$ put
   $A=\prod_p\operatorname{tr}_{\mathbf2}U_p/2$, with
   multiplicities and the factor $1/2$ inside the product.
   Then at the stated product tests
   $$
                    \left\langle A\prod_i Q_i\right\rangle
                         -\prod_i\mu_i\ \longrightarrow\ 0 .          \tag{2}
   $$
   In particular the listed plaquettes can be on one
   common time layer with arbitrary spatial separation.
   In (2) one can use time factors from a fixed compact
   family in the uniform norm by (1) and scalar counting.

## 2. A bound retaining all coincidences

Transfer in $x$, with length $L$, the physical parity
at the seam and intermediate vacuum $Z_2$.
For a fixed list of local factors group their bounded
$x$-intervals if the intervals touch or are neighbors.
The total number of occupied layers, including a fixed
padding, is bounded. Each group has neutral exterior.
In the notation $\tau=Z_2^{1/(2L)}$ of
[layer (1)](wilson_magnetic_layer_dec23.md), blob
**258107cb994c1b6873004e745281c67c2b684e49**,
a group of width $w$ between kinetic midpoints costs
at most $C\tau^{2w}$ in Schatten $L/w$.

Indeed split the local polynomials into bounded
matrix entries and site rows. Slice multipliers are
bounded. On each slice with rows use their **joint**
coherent insertion represented in the middle of the
two lift factors, as in
[spatial lift §4](wilson_thermal_lift_dec20.md)
and [strips §1](wilson_cell_strips_dec22.md).
The middle norm is bounded by a constant per row
also on a coincident slice. A crossing link can be
read on its bounded color slots, using the gauge
rotation on the adjoining slice or the corresponding
projection on the cut. In the latter description
the tensor Gauss projection is contractive and
commutes with the transfer on the lifted slots.
The unrestricted half norm in layer (1) is at most
$2\tau$ before the bounded multiplicity from any
identity tensors. The bound on the group follows by
Hölder on its $2w$ halves. Expand only at the boundedly
many marked slices. An invariant exterior permits
the neutral projection on the unmarked gaps, including
between consecutive groups. This uses no positivity
of the physical parity trace.

Fix the $x$ positions of the pair blocks first.
If their padded layers are mutually disjoint and
avoid the marked groups with one free layer between
them, insert blocks (1) and use Hölder on the one
circle. There is one factor $Z_2/Z_1\le2$. The $x$
sums then have weight $1/b$ each. Otherwise one
$x$ index has only boundedly many choices after
fixing the others and the marks. By
[strips (1)](wilson_cell_strips_dec22.md), blob
**8b1b08810f3ba71ff450245649eeb9fdb91e2af6**,
with no selected segments the expanded words cost
at most $C\beta^r$ for $r$ pair factors. Here all
open paths in each dot collapse to a vertical line
and all local links can be expanded separately.
The normalized time-square counts cost at most $d$
per pair. The exceptional contribution is at most
$C(\beta d)^r/b=o(1)$. This proves (1). The same
argument works on independent reflected copies and
translated interval grids within the fixed box.

For later use, if a specified pair factor is restricted
to starts in a time window of width $\epsilon b$
for fixed $\epsilon>0$, its ordinary layer count
uses $J=\epsilon b^3/d\ge N^2$ eventually. The bound
is then $C\epsilon+o(1)$ by the proof of (6) in
spectators. If this restriction is imposed on several
factors, keep one $\epsilon$ for each. The constants
in front use the weight suprema and are independent
of $\epsilon$. Exceptional layers still cost $o(1)$
at fixed $\epsilon$.

## 3. A complete group of pairs on one side of a time cut

Use true time with the weighted columns of
[spectators §2](wilson_magnetic_spectators_dec23.md).
A word to the left of a cut and its continuation to
the right give the inner product of the corresponding
two columns, with the orientation on one side reversed.
A column includes its unmarked end steps up to that cut.
The right inverse powers of the positive neutral
transfer leave the precise complementary thermal
power. Only $O(b)$ steps are needed here, with
$2O(b)<N$ eventually. All columns use the reachable
subspace of [the cylinder (1)](wilson_electric_cylinder_dec23.md)
on long cylinders. The fixed box has only polynomially
many sites even there. We apply this paragraph to gauge
polynomials alone.

For a word of any of the above pairs together with
the plaquette traces its column norm at an exterior
cut is bounded. Its square is the integral with an
independently summed reflected copy, bounded by (1).
Reflect the entire electric clover with its minus
sign and keep the vertical dot, so the reflected
weights are again on a translated interval grid.
A cut in an unmarked gap suffices. For a **pure**
word $W$ of pair factors with product tests as in
(2), let $V_W$ be this column and $\mu_W$ the product
of their scalars in the same orientation. Then
$$
                        \|V_W-\mu_W 1\|_w\longrightarrow0 .         \tag{3}
$$
Indeed apply spectators (1) to $W$, and to $W$ with
its reflected conjugate. The first gives the cross
term with the identity. The second gives
$\|V_W\|_w^2=|\mu_W|^2+o(1)$ since each reflected
scalar is the conjugate. For this last sign, the
zero-frequency mixed electric–magnetic entry is zero
and both equal-type signs multiply to one. The start
grid can be kept unchanged by reflecting across a
plane of time $u+(d-1)/2$ with $d\mid u$ in the
unmarked gap. The displacement of such a plane from
a prescribed interior macroscopic cut may be taken
at most $d$. Reflected smooth time weights then
vary by $O(d/b)$ about a fixed reflection, controlled
by (1). More generally use compactness of the scaled
cut positions and (1) along subsequences. This proves
(3) from the **summed** moment theorem. It requires
no rate of convergence for individual time lags.
The identity column is unchanged by neutral padding.

## 4. An initial layer with plaquette traces

When the earliest remaining marks are plaquettes,
group marks having the same initial true time,
taking a spatial plaquette at its slice and a
crossing plaquette on the step starting there.
In temporal gauge a spatial product at that slice
is a multiplication $M$ with modulus at most one.
With $h=1/\beta$, the positive spatial thermal
measurement of [patches (1)](wilson_electric_patches_dec23.md),
blob **66319010c7f5eb0647059110a4761fe2fc3164bb**,
gives $\|(M-1)1\|_w\le C h$. In fact each factor
has difference $-E_f$ with second moment at most
$C h^2$, and we can telescope at arbitrary positions
on the slice.

For the crossing marks the product of the normalized
traces minus one has a finite expansion
$$
 \sum_{\alpha\ \text{terms}} A_\alpha(U) B_\alpha(V),
 \qquad
 \sum_{\alpha\ \text{terms}} A_\alpha(U) B_\alpha(U)=0 .             \tag{4}
$$
Here $V$ is the earlier spatial array and $U$ the
later one. Each loop reduces to a link on one slice
and its inverse on the other. These are bounded
spatial polynomials of bounded total degree, with
no diameter condition on the union. Multiply the
$B_\alpha$ by $M$ if needed. Formula (4) is preserved.
In the column starting from $1$ subtract identity
propagation on this crossing between the two
multipliers. The resulting error has norm
$O(\sqrt h)$. To check this use (3)–(5) of
[intervals](wilson_electric_intervals_dec23.md),
blob **e876fd829b6554b2257ddabba24a51871b41be50**.
The proof of its (5) uses only the diagonal zero
and the multiplier bound (3), hence gives
$C d(V_1)d(1)+\mathfrak e_N$ against a column
$V_1$ here. In that energy form $d(1)=\sqrt h$
and $d(V_1)\le\sqrt{1+h}\|V_1\|_w$. Use the
error itself as $V_1$ and solve the quadratic
inequality. The letter $d$ in this energy form
denotes the form of intervals, distinct from
the interval length above. Those estimates still
hold by the ratio tails in spectators §2, or
directly for the bounded-width marked layer and
the reachable sites. For the omitted crossing,
ordinary propagation on $(M-1)1$ costs at most
twice its norm plus negligible error.

Thus the whole initial layer differs from the
identity on the initial column by $O(\sqrt h)$.
If the very next mark begins on the ending slice,
place that slice's multiplication on the next
side of the cut in spatial centering. The square
for this next column includes the two ordered
marks on their common slice and is still bounded
by (1). In temporal gauge the exterior states
are neutral, so the unrestricted interior step
used in (4) gives precisely this reading.

## 5. Removal in time order

For fixed $\epsilon$ remove from every pair weight
the starts within $2\epsilon b$ of any marked time,
using smooth windows with a plateau of width
$\epsilon b$ on either side. The total change in
(2) is at most $C\epsilon+o(1)$ by §2 and absolute
summability of the scalar lags. Split the remaining
smooth temporal weights between the gaps of
successive marked times. There are boundedly many
terms. For fixed $\epsilon$ the smooth factors
belong to a compact family in the uniform topology
after taking closure, since scaled marked positions
are bounded. Each surviving interval lies in the
selected gap, with a macroscopic buffer.

Starting from the earliest time, remove a complete
group of pair factors before the first plaquette
layer by (3) and Cauchy–Schwarz against the
remaining column from (1). Then remove that
plaquette layer by §4 and the same bound. Repeat,
using translation invariance of the thermal
exterior at each removal. This takes only a fixed
number of steps. With no marks left use spectators
(1). Take the cutoff limit first and then
$\epsilon\downarrow0$. This proves (2) even when
the number of distinct marked layers changes along
the sequence, by passing to subsequences with a
fixed ordering and coincidence pattern.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
