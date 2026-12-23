# The color law in a differentiated Wilson singlet

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
D03. Use [the contact prescription (1)–(7)](wilson_repeated_jets_dec23.md)
on the stated signed sequence. The subscripts on offsets
below specify coordinate components in the Euclidean chart.

## 1. Full distribution

At each differentiated vertex and each term of the finite
stencil expansion, label a slot by the **spatial triple** of
its offset from the anchor. Give distinct triples independent
probability Haar matrices in the adjoint, using the **same**
matrix at every occurrence of the same triple. These matrices
transport to the corner. Take independent lists at different
vertices. In the independent-path prescription average $T$ with
the transposes of these matrices on its equation colors.
In the common prescription use the original tensor on the
equation colors without this averaging. Use precisely the same
row coefficients and test rule (7) in both prescriptions.

For $k=Q$ sum over the equation-to-slot bijections of
[local products §3](wilson_local_products_dec23.md), including
the sign $(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$ for the
ordered partner permutation $\pi$, and $+C^{-1}$ per mixed
pair. Include the ordinary inverse color metric and the
original $K_1$ pairing of all undecorated external clovers
and clovers left from the other vertices. Their odd total
has zero reading. Use one four-volume integral per independent
undecorated vertex, ordinary contact and clover pair, and
product probability Haar for the terminal variables. Apply
(7) separately to every slot of every differentiated vertex
and sum the stencil terms. At $k\ne Q$ use zero. With the norm
and uniformity of the preceding proof the difference of the
actual prescribed integral from this rule tends to zero.

## 2. An averaged matrix at one anchor

It suffices to consider a fixed stencil term. Each differentiated
vertex after (7) has one bounded matrix coefficient at site $x$
and weight $a^4$. We prove that its sum against a fixed scalar
test converges in mean square under the absolute vacuum divided
by $Z_1$ to the asserted average times the test integral.
No conditional distribution of the remaining links has to
converge at fixed $x$.

Let $P=\lceil\beta^6\rceil$. Restrict the anchor to cell
coordinates more than $10P$ from each face. The lost $a^4$
volume is $O(aP)$ on fixed supports. Use the first and second
moments of the sum, with conjugation in the second. Exclude
pairs of anchors whose spatial triples have distance at most
$100P$ in the maximum norm. Their $a^8$ volume is
$O((aP)^3)$. All excluded terms have bounded coefficients.
The absolute vacuum and the signed vacuum differ negligibly
here by [the polynomial estimate §2](wilson_current_products_polynomial_dec23.md).
On the remaining placements all offsets are bounded, independently
of the spacing.

At one anchor put a tree gauge on a box of fixed size containing
the stencil and the ends of its paths. All links in that box
then differ from identity in mean squared chord by $o(1)$,
uniformly in the anchor, by
[the face estimate §4](wilson_repeated_translation_dec23.md).
One may implement the frame at each site by a fixed product
of links inside the box. Thus dropping a bounded number of
short links in this frame costs $o(1)$ in the moments. For (4)
all remaining common matrices cancel from $T$. The matrix
averages for this case follow already.

For independent paths, endpoints with one spatial triple have
the same time-last path up to a bounded final vertical portion.
Those with different triples have distinct vertical columns.
For each column select a common time segment at depths in
$[2P,4P]$ **below** the anchor time. It is used in its entirety
by precisely the paths of that triple. No other vertical column
uses one of its bonds. No spatial run uses a temporal bond,
and the two-anchor exclusion keeps the two lists disjoint.
The local boxes and the tree frame matrices are off the cuts.
Apply [the simultaneous cut calculation (2)–(3)](wilson_cell_strips_dec22.md)
to these finitely many segments in the signed vacuum. Each
fixed-radius matrix or frame is a polynomial in boundedly many
link entries. Its bonds can be included as one-step carriers.
The total error is bounded by $C\exp(-cP/\beta)$.
In the constant term, the portions before and after a cut,
common to the same triple after the local replacement, are
absorbed on the two sides of its Haar argument. The frames
from the other triple or anchor do not use the cut. The
remaining tensor is exactly the stated Haar average in the
first moment and the product of the two averages in the
second. This also works when the paths start at the very
same grid corner. Uniform quadrature and the expansion of
the squared difference now give the asserted mean-square
limit.

## 3. Joint tests and other fields

For a product test apply the preceding result to each of
the finitely many differentiated vertices after (7).
Each such sum is bounded deterministically. Telescope the
product and use Cauchy–Schwarz against the sum of all the
remaining clovers, with the uniformly bounded terminal
test outside its squared norm. This gives the asserted
limit without an independence assumption between those
clovers and the path matrices. The remaining clover and
terminal calculation is exactly [density (1)](wilson_magnetic_density_dec23.md).

For uniformity on joint tests there is also a direct finite
rank approximation argument. After (7), keep one four-vector
argument per differentiated vertex. On a slightly larger
compact box divide each of these arguments into cubes of side
$\eta$ and interpolate the test by a smooth partition of unity
subordinate to their doubles, sampling it at one point of
each cube in the **differentiated vertex arguments only**.
Use the zero extension. The error is $C\eta$ also in the
remaining clover derivatives by one further derivative of
the original test. The deterministic coefficient bounds,
the uniform clover second moment at each fixed placement and
Cauchy–Schwarz therefore bound its full integral by $C\eta$.
At fixed $\eta$ there are finitely many fixed products in the
sampled variables. The remaining tests vary in bounded smooth
balls. Use the moment and clover limits just proved and then
send $\eta$ to zero. This proves the uniform assertion without
a bound depending on the tensor rank of the incoming test.

## 4. A mixed contact that survives only a joint color calculation

Take two gluino slots at the same invariant vertex with
their colors contracted by the adjoint inner product.
Give both a forward difference in one fixed spatial direction
$\mu$. Take two equations first, both with the same fixed
orthonormal external color. Contract their spin outputs with
rows of $C$ selecting two distinct spin components in slot
order. Use no clovers, terminal one and a test equal near
all contacts to
$$
               (Y_{1\mu}-X_\mu)(Y_{2\mu}-X_\mu)\, f(X)
$$
with $f$ smooth of compact support. Take fixed compact cutoffs
on the equation arguments equal to one near that support.
Only the identity assignment survives the spin contractions,
and only the two forward endpoints survive the test.
The color product is one because the paths are identical.
The two ordered equations cross once in their contraction
with the slots. The resulting limit in **both** prescriptions is
$$
                           -\int f(X)\,d^4 X .                      \tag{8}
$$
This is also the raw corrected-equation measurement: there
is no residual field pair and (3) vanishes in its subtracted
part. The zeroth terms of the two forward differences vanish
on the test. By contrast one spatially shifted slot and one
unshifted slot with the corresponding linear test have
independent columns and zero original limit. Two separate
one-slot projections would incorrectly predict zero in (8).

For a single active slot in a nonzero invariant product,
all the other slots together transform in the one remaining
adjoint channel. A nonzero spatial offset in the active slot
is killed by its Haar mean. A purely temporal offset survives
with the original tensor. This supplies the composite
projection in [the local displacement calculation](wilson_repeated_profiles_dec23.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
