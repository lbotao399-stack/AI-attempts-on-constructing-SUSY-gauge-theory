# A fourth color moment missed by independent single and pair projections

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
D03. Use [the covariant products and contact prescription](overlap_repeated_jets_dec23.md)
on the [six-run sequence](overlap_edge_target_dec23.md).

## 1. Color rule for an arbitrary fixed list of offsets

For one fully assigned differentiated vertex expand the ordered
stencils. Group their offsets $d$ by the pair $(d_y,d_z)$ of
spatial components. Within one group write $i=d_x$ and $j=d_t$
for the other spatial and the temporal components. For every
distinct $i$ take two independent adjoint probability Haar
matrices $A_i,C_i$. For every distinct $j$ take a third such
matrix $B_j$, all matrices independent. These letters here
label transport factors. Use the **same** factors on repeated
labels within this group. Use independent lists between groups
and between vertices. The joint color rule for the original
paths is to use
$$
                            A_i B_j C_i                              \tag{1}
$$
for the transport to the corner, hence its transpose on
the assigned equation color entering the vertex tensor.
Average the resulting tensor over the indicated finite
product of Haar measures. In the common prescription use the
original tensor on the equation colors without averaging.
This supplies exactly the two color rules required in
[the distribution formula (1)](overlap_repeated_jets_dec23.md).

## 2. Proof using the original gauge integral

First work with a single vertex, a fixed tuple of offsets
and a scalar test on the anchor. Include also the short
covariant paths of the row coefficients. The weighted sum
of its color matrices with one $a^4$ per anchor converges
in mean square to its stated tensor average times the test
integral, component by component.

To prove this, take the first and absolute second moments
using the original positive normalized law. Ignore anchors
within $10P$ of any cell face with $P=\lceil\beta^{14}\rceil$.
This loses $O(aP)$ volume. For a pair of anchors ignore those
within $100P$ of one another in **both** the $y,z$ coordinates.
This loses $O((aP)^2)$ in the pair volume since each support
is fixed. All finite matrix coefficients here are bounded.
No factor of $a^{-1}$ remains after the test operations.
For a common return path only bounded local transports remain
at each anchor. The fixed box estimate of
[the derivative contact §4](overlap_repeated_translation_dec23.md)
makes these identity in a tree frame in mean square with
$o(1)$ error. The common path disappears by invariance.

For the independent rule, work within a fixed $y,z$ group.
Suppress its two fixed offsets in the coordinates and write
$x,t$ for the anchor's cell coordinates. The last three runs
for $(i,j)$ are in the following order:
$$
 \begin{array}{c|c|c}
    \text{direction}&\text{fixed coordinate}&\text{interval}\\ \hline
    t&x+i-P&[0,t+j-P]\\
    x&t+j-P&[x+i-P,x+i]\\
    t&x+i&[t+j-P,t+j].
 \end{array}                                                        \tag{2}
$$
The first three runs depend on the group and $i$, independently
of $j$. Let $D$ exceed twice the largest absolute offset plus
ten. For each row of (2) remove at most $2D$ end bonds at each
end so that the remaining product is identical for all uses
with its indicated fixed coordinate. Explicitly use
$[D,t-P-D]$, $[x-P+D,x-D]$ and $[t-P+D,t-D]$
in the three successive rows. The omitted portions are of
bounded length. At the four junctions
$$
     (x-P,0),\quad(x-P,t-P),\quad(x,t-P),\quad(x,t)
$$
use a common tree frame for all the ends in a box of fixed
size depending on $D$ about that junction, in the four-dimensional
cell chart. A box can extend through the spatial or temporal
coordinate origin using the lattice lift. Within such a box
all bond deviations from identity in this frame tend to zero
in mean square by the cited face estimate. This follows by
writing each chord using only finitely many elementary square
moves. The frame at a site is an actual finite tree product.
Errors in the moments from suppressing the short portions
in these frames tend to zero by boundedness. At the initial
junction the entire preceding path, in the corresponding
frame, may be retained. It is common for fixed $i$ and group.
The last frame rotation cancels from the invariant tensor.
The box at that last junction is chosen common to **all**
groups at this anchor. Arbitrary inverse occurrences use
the same frames.

Each distinct remaining long product of (2) admits a segment
of length $cP$, with $c>0$ depending only on the finite list,
used in its entirety by exactly its indicated occurrences.
For the first row take the time band from $t-4P$ to $t-3P$.
For each of the last two take the middle third of its length.
No earlier spatial $x$ run at time zero uses the second band.
The last two rows lie in different directions and their
selected interiors are separated by a fixed fraction of $P$.
The two time columns in the first and third rows have
different $x$ coordinates even after bounded offsets.
The different $y,z$ groups use distinct bonds in all three
bands. The pair exclusion keeps the two anchor lists disjoint.
The initial $y,z$ runs use neither of the selected directions.
None of the short frame products touches these interiors.
For parallel lines that are close, divide the common band
into $2l+1$ parts for $l$ such lines, using part $2u$ on
line $u$ as in [the staggered cut proof §2](overlap_repeated_endpoints_dec23.md).
Thus the lengths exceed $\beta^{10}$ and different selected
bonds on different cuts are farther than $\beta^6$ apart
for large cutoff.

Replace these cuts in the insertion by fresh Haar arguments,
one at a time by [segments §§2–3](overlap_edge_segments_dec23.md),
with total error negligible. The unaffected portions of each
long product in the fixed frames are common for a given label.
Conditional on the remaining matrices, absorb the common
portions on both sides into each Haar argument. Absorb also
the prefix preceding the first row into its first argument.
This uses no independence of physical links. The first and
third products therefore supply independent factors labelled
by $i$, the middle one a factor labelled by $j$, **in that
order**. All groups and the two anchors now have independent
lists. This proves the first moment and the factorization
of the second, hence the mean-square convergence by quadrature.

At fixed separated tensor test sum the differentiated anchors
one at a time. Each such sum is bounded deterministically,
so a telescoping expansion also gives mean-square convergence
of their product. Multiply by the clover sum and the bounded
terminal test using the clover second moment from the preceding
proof. The remaining clover and terminal integral has its
original limit. For joint tests interpolate only in the
differentiated anchor variables after (1) of that proof, by
a smooth partition on a fixed mesh of side $\eta$. The
uniform error in the remaining clover derivatives is at most
$C\eta$. The same second moment at fixed placements bounds
its contribution by $C\eta$ independently of cutoff. At fixed
mesh there are finitely many products of fixed anchor tests,
with clover tests in a bounded smooth ball. Take the cutoff
limit and then $\eta\to0$. This proves the stated uniformity.

## 3. A surviving rectangle in the original physical reading

Every two distinct offsets of the same group give two
independent Haar matrices in (1). For equal $i$ condition
on $A_i,C_i$ and use the two $B$ factors. For different
$i$ condition on all $B,C$ and use the two $A$ factors.
In particular one active slot and an unshifted nonempty
set of other slots lose every nonzero offset by the Haar
mean at that one slot. Four distinct offsets can behave
differently.

Use a vertex with four ordered slots and, in order, rows
$$
          1,\qquad T_t-1,\qquad T_x-1,\qquad
                               (T_x-1)(T_t-1).
$$
Its weight in the site sum is $a^{-6}$. Pair the colors of
slots one and two, and of slots three and four, by the
adjoint inner product. Use four equations first. Contract
their spin indices with rows of $C$ selecting four distinct
slot components in order, and contract their colors in the
same two pairs by the inverse color metric. Use no clovers,
terminal test one and a smooth test equal near the contact to
$$
 f(X)(Y_{2t}-X_t)(Y_{3x}-X_x)(Y_{4x}-X_x)(Y_{4t}-X_t) ,
$$
with compact supports and fixed cutoffs one near the support
of $f$. Only the identity assignment survives. The crossing
sign is $(-1)^6=1$ and the mixed sign is $(-1)^4=1$.
Only offsets $(0,0),(0,1),(1,0),(1,1)$ in the $(x,t)$
coordinates contribute. Each selected term has coefficient
one. All lower Taylor terms vanish. The site powers times
the test give $a^{-6}a^6 a^4=a^4$. Write $R_{ij}=A_iB_jC_i$.
The original color factor after taking the limit is
$$
 \begin{aligned}
 \mathbb E\!\left[
 \operatorname{Tr}(R_{00}R_{01}^T)
 \operatorname{Tr}(R_{10}R_{11}^T)\right]
    &=\mathbb E\big[(\operatorname{Tr}(B_0 B_1^T))^2\big]\\
    &=1 .
 \end{aligned}                                                      \tag{3}
$$
The last equality is adjoint character orthogonality, or
the Haar second moment $\mathbb E[R_{ij}R_{kl}]
=\delta_{ik}\delta_{jl}/3$ in an orthonormal real frame,
with the subscripts here denoting **entries of a single**
adjoint Haar matrix. Therefore the original ordered physical
reading with its required quadratic equation correction tends to
$$
                            \int f(X)\,d^4 X .
$$
No residual field pair can contribute since $k=Q$. With
the common returns the answer is $9\int f(X)\,d^4 X$.
Replacing four distinct paths by independent Haar matrices
would give zero. This is a fourth moment of the short-distance
transport contact. It provides no noncoincident interaction
witness for D05.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
