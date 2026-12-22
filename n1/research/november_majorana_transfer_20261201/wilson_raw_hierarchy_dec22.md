# Joint raw curvature, gluino and equation readings on nested Wilson cells

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at D02–D04. Human operator Li Botao. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. Base **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.

## 1. Limit at fixed tree sizes

Use the [two-clover interval](wilson_raw_interval_dec22.md)
at **5500a1042b9d005fffc6682a60fedf54e5d0cad5**,
including its original $N^4$ thermal Wilson law, signed $Z_1$
and ordered adjoint clover convention. For $j\to\infty$ take
$$
 a=(36\cdot3^j)^{-1},\qquad N=36\cdot3^{2j},\qquad
     \beta=4/g^2=4\log N,\qquad |m|\le1/2592.                        \tag{1}
$$
The side $Na=3^j$ tends to infinity. Use all spin and
adjoint components, in a fixed order of $k$ equations,
$l$ gluinos and $r$ clovers, with these insertions at
the fine site $u$ before summation over sites:
$$
 \begin{array}{ll}
  a^{3/2}\operatorname{Ad}(U_{{\rm root}\leftarrow u})
                      (D_W(m)\lambda)(u),&
  a^{5/2}\operatorname{Ad}(U_{{\rm root}\leftarrow u})\lambda(u),\\[1mm]
  (a^2/g)\operatorname{Ad}(U_{{\rm root}\leftarrow u})F_{\mu\nu}(u),
                 &0\le\mu<\nu\le3 .
 \end{array}                                                       \tag{2}
$$
The equation–equation contraction is subtracted as in
[critical products (3)](wilson_critical_products_dec21.md).
There is **no other subtraction**. In particular there is no
Taylor operation on any clover or restriction to a Pfaffian support.

Use for each label $i$ its own ternary side $b_i$ in fine units,
initially fixed as $j\to\infty$, with cells $z+[0,b_i)^4$
based at $z\in b_i\mathbb Z^4$ on the centered lift. Transport
by the [time-first digit paths](wilson_forest_graph_dec19.md)
§2 to $z$. Use the original seam signs for fermions.
The adjoint shifts are unitary with those signs, as required in
[WilsonFrame.shiftU and lap_factor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L56).
In particular the scalar Wilson part of $D_W-m$ is the sum over
axes of $(1-T_\mu)^\dagger(1-T_\mu)/2$. No gap of $D_W$
is used. Tests are smooth jointly in the original physical
positions with support in a fixed centered box. Use
$\mathcal T$ of [spacetime readings §1](wilson_spacetime_readings_dec22.md),
the maximum of the sup norms after $(1-\Delta)^4$ in any subset
of the original arguments, with the physical Laplacian $\Delta$.
Take finitely many component tests by linearity.

Denote the resulting normalized reading by $\mathcal I(\Phi)$.
For a pair of labels $i,j'$ put $B=\max(b_i,b_{j'})$ and
$h=\min(b_i,b_{j'})$. For an equation and an ordinary gluino
let $c_{ij'}$ be the on-site spin contraction with $C^{-1}$
in that order, times their inverse adjoint metric entry and
$(h/B)^4$. For two clovers, let $K_{ij'}$ be their inverse
adjoint metric entry times
$$
 \frac1{B^4}
 \sum_{\substack{u\in[0,b_i)^4,\ v\in[0,b_{j'})^4\\
                        {\rm integer\ offsets}}}
        P^{\rm cl}_{\mu\nu,\rho\sigma}(u-v) .                       \tag{3}
$$
Here $P^{\rm cl}$ is the infinite lattice one-color curl
projection with the two oriented four-leaf averages.
See [the contact calculation](wilson_raw_contact_dec22.md)
for its multiplier. There is no factor three in (3).

Let $\pi$ match each equation to an ordinary row in external
label order, and let $\mathcal M$ be an unordered perfect
matching of the $r$ curvature labels. Write $\Phi_{\pi,\mathcal M}$
for restriction identifying the two physical arguments of
each pair. Use one Lebesgue four-volume per resulting variable
and the empty matching convention. The limit is zero for
$k\ne l$ or odd $r$. For $k=l$ and $r$ even,
$$
 \boxed{\displaystyle
 \lim_{j\to\infty}\mathcal I(\Phi)
   =(-1)^{k(k-1)/2}
    \sum_{\substack{\pi\in S_k\\{\rm partner\ permutations}}}
     \operatorname{sgn}(\pi)
        \left(\prod_{i=1}^k c_{i\pi(i)}\right)
       \sum_{\mathcal M\ {\rm clover\ matchings}}
        \left(\prod_{\{i,j'\}\in\mathcal M}K_{ij'}\right)
                 \int\Phi_{\pi,\mathcal M} .}                      \tag{4}
$$
Both limits are uniform in mass with error $o(1)\mathcal T(\Phi)$
for fixed orders, supports and sides. In the product involving
$\pi$ the second index denotes the corresponding ordinary label.

## 2. Which root projections contribute

Use the polynomial identity of critical products (3) with no
front and keep the original component indices. It applies to
these link-dependent rows before any gauge integration. For
$k>l$ the result is zero. For $k\le l$ it assigns the $k$
equations to distinct ordinary rows. Each assignment forces
a common site per pair at weight $a^4$. There remain $p=l-k$
ordinary slots, carrying the complementary undivided source
minor. For odd $p$ the reading vanishes by parity. The formula
uses the full minor also on singular matrices.

After assignment every external color is still at its own
root, including the two colors of each contact. Gauge changes
at distinct roots are independent in the signed integral.
Project each root tensor to invariants. A root with only one
external color kills the reading. A root with two gives the
orthogonal projection
$$
                   y\otimes y'\ \longmapsto\
                  \tfrac13 (y\cdot y')\,{\bf g}^{-1},               \tag{5}
$$
where $\mathbf g^{-1}$ is the inverse adjoint metric. This uses
irreducibility and the three-dimensional metric trace. The
formula acts on the transported color slots, also when a
root lies on another path.

The individual readings with these projections before site
weights cost at most $C\beta^{r/2}$, with $C$ allowed to depend
on the fixed sides. Expand the clovers and finite paths into
entries and apply critical products (1) to the **whole** ordered
integral. All nonadjoint temporal slots from a clover occur in
neighbor pairs and all path lengths are fixed. Permutation
signs, coincidences and spin projections cost fixed constants.

Join labels if their roots agree and also join each assigned
equation to its partner. Each resulting component has at least
two labels. For a component choose one position in the physical
box at cost $C a^{-4}$. Its other positions are within a bounded
lattice distance, since root equality uses bounded sides and
each assignment enforces equality of sites. For $u_0$ such
components the net power of $a$ is
$$
        4k+\tfrac52p+2r-4u_0
          =\tfrac12p+2(2k+p+r-2u_0).                               \tag{6}
$$
It is positive unless $p=0$ and every component is a pair.
In particular one may have two different root sizes on an
assigned pair. If their roots are distinct, each must have
another partner at its root, so this is a larger component.

In the remaining case the equation pair uses sites in the
intersection of two cells with the same root. On the smaller
cell the two paths are identical, since the extra leading
digits are zero. Their transports cancel in the actual
charge contraction. An independent root has $h^4$ choices
for this common offset. For a clover pair (5) gives the
scalar of interval §1 on the two paths with factor one
third. In the product of these pair expressions now allow
**all** root choices independently. Previously excluded
coincidences of two different pair roots cost at most
$C a^4\beta^{r/2}\mathcal T(\Phi)$ by fixing both pairs
from one anchor. This also bounds the independently
projected pair expression on those coincidences. There are
only finitely many matchings and orders. This justifies
the extension without assuming that projections on
coinciding roots were originally independent.

## 3. Spacetime summation at fixed sides

For each term keep the offsets from the roots fixed. Replace
all test positions by their own pair root at total cost
$C a\beta^{r/2}\mathcal T(\Phi)$. This estimates a
difference of two tests on the **same** fields. The gradient
bound follows from the separated Fourier expansion of
spacetime readings §2. In a slightly larger fixed box this
expansion has absolute coefficient sum bounded by
$C\mathcal T(\Phi)$, including first derivatives, since
the frequency shell count in each argument is cubic and
the decay has order eight. Each mode is now a product of
bounded profiles of the roots. Each root has a factor
$a^4$, and its sum runs over the lattice of spacing $B$
in fine units. Equation pairs have become deterministic.
For the clovers keep all the remaining paths and the
single common thermal trace.

Reserve a factor $a$ for each time sum. At any fixed
allowed time a spatial profile has modulus bounded by
$C a^3$ on a cube of side $O(1/a)$, possibly restricted
to the root subgrid, so its $\ell^1$ norm is bounded.
The square root of its absolute value satisfies local
sheets (1). Indeed at most $C(1+1/(a\lceil\beta\rceil))^3$
boxes of side between $\lceil\beta\rceil$ and
$2\lceil\beta\rceil$ meet the support and $a\beta\to0$.
This works for any fixed translate and for the given
Fourier modes. The relative paths, both clovers of every
pair and the neighboring slices are contained in
intervals of a fixed width $s$ about the root time.
Choose the same padding for every pair. Time tuples with
two such intervals meeting or adjacent cost $C a\beta^{r/2}$
after summing absolutely, by the preceding whole-word bound
and at most a bounded number of neighboring times for
the second root.

For disjoint intervals, use (1) and (6) of the
[two-clover interval](wilson_raw_interval_dec22.md).
In cyclic order start after the long gap outside the
support, which contains at least $N/2$ blank slices eventually.
In the normalized product replace each $M$ by
$u_N\varrho^{s/N}$ in succession. The scalars are bounded
by (1) there and trace Hölder. The weight from all the
previous replacements becomes part of the exterior gap.
For the difference at the current interval take
$(N-2s)/2$ units from that preceding gap. Its normalized
Hilbert–Schmidt norm together with the difference tends
to zero by (6) there, since $\|w\|_\infty\le C a^3$.
The reciprocal exponents used sum to
$$
                 \frac{N-2s}{2N}+\frac{s}{N}=\frac12 .
$$
All remaining factors cost at most a constant by Hölder.
The resulting error is uniform over the times, so it
still tends to zero after the bounded time quadratures.
Restore the omitted time tuples in the bounded scalar
product at cost $C a$. This argument factors the pair
averages only after integration and in the limit.

The scalar mean at any fixed displacement equals the sum
of its spatial weights times the free dot product up to
uniform $o(1)$ by the signed patch theorem. Each component
has precisely the four-leaf average and the three colors
are independent in this free calculation. The factor three
from the dot product cancels the third in (5). At fixed
offsets the bounded periodic symbol has the infinite-volume
limit by Riemann summation. Each final root sum with weight
$a^4$ gives $B^{-4}$ times its physical integral, by the
ordinary mesh estimate at spacing $aB$. Summing the remaining
finite offset lists gives (3), and $h^4/B^4$ for the mixed
pairs. The permutation factor in (4) is the original
ordered determinant at $p=0$. Restore the test coefficients
with their absolute summability. This proves (4).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
