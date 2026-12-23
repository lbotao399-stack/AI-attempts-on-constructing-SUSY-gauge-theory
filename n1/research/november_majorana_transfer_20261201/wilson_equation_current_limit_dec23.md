# Physical Wilson currents with the three-slot contacts retained

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E07,
E10, E12 and E13 at D02–D04. Li Botao, human operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [target and regulator](wilson_equation_current_target_dec23.md)
and [ordered tensors (1)–(7)](wilson_equation_current_tensor_dec23.md),
blob **a5295534f89b6f00a0438f5f6fefb7391242b0ec**.

## 1. A signed limit without subtracting the current collisions

Use the common path going in $x,y,z$ order and then in true
time for all transported fields. The gauge singlet currents
and breakings have no external transport. Keep (1)–(2) of
ordered tensors with arbitrary fixed $l,c,r,n\ge0$, thus
$k=l+c+3r$. Write $H(\Phi;W)$ for the density of this actual
ordered coefficient and $H_\emptyset$ for the vacuum density
in the same observed terminal variables $W$.

Define $\mathcal J(\Phi)$ by the following application of the
[clover contact rule (1)–(2)](wilson_magnetic_cells_dec23.md).
The number of clovers after the equations act is $n+c$.

* Keep the equation-first alternating sum of (3) of ordered
  tensors, contracting the slot tensors at each current and
  ordinary gluino as in §1 there. Put all three partners of
  each breaking at its anchor and use **only $\mu=0$** in
  (6) there. Use the same partner assignment on the test.
* Take unordered perfect pairings of the $n+c$ clovers, with
  the inverse adjoint metric and $K_1(p,q)$ of the clover rule
  on each pair. The planes on the $c$ new clovers still carry
  their respective spin matrices. Sum over all those planes.
  At odd $n+c$ use zero.
* Identify the arguments within each pair. Integrate once with
  physical Lebesgue four-volume for each ordinary contact,
  each triple at its breaking, and each paired clover location.
  There is no separate integration for any of their partners.

If $d=k+l+c+r+n$, put $M=8d+2$. Use the maximum supremum
norm of all partial derivatives through order $M$ of the
smooth joint test, with all its component choices. Uniformly
at fixed support and orders on the two domains of the target,
$$
 \boxed{\begin{aligned}
 \mathcal A_s(g^{-r}H(\Phi;\cdot)-\mathcal J(\Phi))
     &\le o(1)\|\Phi\|_{C^M},\\
 \mathcal A_s(g^{-r}H(\Phi;\cdot)/H_\emptyset-\mathcal J(\Phi))
     &\le o(1)\|\Phi\|_{C^M}.
 \end{aligned}}                                                     \tag{1}
$$
In particular with one breaking and any even number of
currents the physical coefficient is $O(g)$ at this equation
degree. There is no need for a test vanishing at any collision.
The coefficient in the first line for a single breaking with
three equations can be nonzero in the limit after dividing by
$g$. Use the last component test in ordered tensors §3 with
the three inverse-charge contacts undone by the external
covectors. The sign in (3) is then $-1$. A test with diagonal
integral one gives $-2$ in that order.

## 2. A placement estimate for either tree

We give details that also apply to the time-first ternary
tree, reading ternary places from high to low and moving in
$0,1,2,3$ order at each place. After (3)–(4) of ordered
tensors and division by $g^r$, every ordinary contact and
each of the $r$ breaking anchors costs a site sum with $a^4$.
The $m'=n+c$ clovers cost $a^2/g$ per site. For a fixed
choice of directions and partners the only carrier paths
are the $m'$ clover paths and the three paths of each
breaking triple. A carrier is one transported adjoint slot.
There are also a bounded number of local links, including
each incoming or outgoing bond of a triple, and the clover
leaves. All have bounded coefficients after extraction of
the displayed factors. The density still uses the complete
signed vacuum.

Let $A=\lceil\beta^5\rceil$. At fixed positions the following
reductions cost less than every inverse power of $N$ even
after all position sums.

1. Form the tree in each cell with all occupied paths, the
   four outgoing grid edges when observed, and their endpoints.
   Inside a cell, before identifying the next roots, the path
   to each visited vertex is its unique prefix. For the
   ternary tree this is [the prefix property in §2](wilson_forest_graph_dec19.md).
   Mark roots, endpoints, occurrences and forks. There are
   boundedly many arms between marks in cells meeting a fixed
   enlargement of the test box. Each arm has at most
   $C(1+\log b)$ straight pieces by the digit rule, and at
   most four in the other tree.
2. Project external colors by the root gauge rotations of the
   signed integral, retaining the terminal Fourier matrices,
   and decompose the coincident path representations on each
   arm as in [the spacetime forest §§1–4](wilson_spacetime_forest_dec22.md),
   blob **d90de782b464879a31b0d82470380e1d4d6e1453**. Each triple
   includes its actual joining link in (5), so its tensor
   is covariant at the two carrier sites. An arm of length
   greater than $A$ and nonzero doubled spin has a straight
   segment of length at least $c_d\beta^4$ disjoint from the
   local links. Apply [strips (1)–(4)](wilson_cell_strips_dec22.md),
   blob **8b1b08810f3ba71ff450245649eeb9fdb91e2af6**, to the
   segment and the other paths. The exponential is at most
   $e^{-c_d\beta^3}$, since $\log b\le C\beta$. One may
   equivalently replace the whole selected segment in the
   insertion by independent probability Haar, keeping the
   trivial component. No link in the weight is replaced.
3. For precision in the Fourier sum, a terminal label $l_e$
   on an edge with at most $d'$ coincident carriers gives
   doubled spin at least $l_e-2d'$ on every subarm of that
   edge. Here $d'\le m'+3r$ is fixed. For $l_e>4d'$ choose
   a longest subarm and omit the bounded number of local
   bonds. This gives a selected straight length at least
   $c_d b$, with label at least $l_e/2$. Dimensions, fusion
   multiplicities, entry sums and $\mathcal A_s$ weights
   are polynomial in $1+l_e$ per such edge. There are
   boundedly many arms in each of these cells. On exterior
   edges there are no carriers or local links and the
   entire product is free. Apply strips (1) simultaneously
   to disjoint selected segments. Summing the exterior
   factors costs at most $(1+C_s e^{-c b/\beta})^{N^{B_0}}$
   and the part with a nonzero exterior label costs this
   expression minus one, up to constants. This leaves a
   bounded number of bounded labels near the support.
   The cuts with length above $A$ can now be made as in
   step 2 with uniformly bounded dimension factors. The
   bare factors $g^{-m'}$ are harmless in these discards.

Keep the nontrivial arms and all occurrences, including those
at isolated vertices. Each remaining component has diameter
at most $H=C_d A$ in the tree metric with terminal vertices
identified. It is a tree, since different roots are at least
$b>H$ apart and a cycle would require at least two of them.
Every component containing an occurrence has at least two.
In fact the projected tensors at the roots and the fusion
tensors elsewhere intertwine the incident representations
and the occurrence indices. With a single triplet, contraction
through trivial arms would require an invariant vector in
that triplet. This argument uses the carrier tensors before
contracting their endpoint indices with the local fields.

Fix the $r$ anchors and their signed neighbor displacements.
Let $u$ count the components containing clovers and no
triple slot. Their placement count and that of all the
other clovers are at most
$$
              C_d b^{4u}(1+H)^{4m'},\qquad 2u\le m'.               \tag{2}
$$
Each of the $u$ components uses one free position. Every
other clover is within $H$ of a placed site or one of the
fixed slots. Only finitely many cells meet the support,
and the site lifts are unambiguous there. Thus the price
in $\mathcal A_s$, after the clover weights, is at most
$C\beta^D b^{-2(m'-2u)}$ for some fixed $D$. Unless the
clovers all occur in separate two-clover components away
from the triples this gains at least $b^{-2}$. This argument
also gives a crude polynomial in $\beta$ bound when any
extra positional restriction is imposed. Ordinary contact
positions are summed independently at their $a^4$ cost.

## 3. Which neighboring hops can survive

Restrict to the leading placements in (2). We may discard
anchors within $4H+4$ of a cell face, or two anchors within
$4H+4$ of each other. Their counts lose at least $b^{-1}$
up to powers of $\beta$, using (2) after fixing the anchors.
Here and below all tolerances can be enlarged by a fixed
factor depending only on the order. The $C^1$ test change
from moving the third partner from its neighboring position
to the anchor costs at most $C a\beta^D\|\Phi\|_{C^1}$ in
the whole reading. This move acts on the test alone.

On the path going in $x,y,z$ and then time, a spatial neighbor
of an interior anchor uses a **different vertical line**.
The two paths have no common vertical bond. Their tree
distance is at least twice the height over the lower time
face, which exceeds $H$. A route through different roots
also has length above $H$. Therefore the third slot at this
neighbor cannot be in the same short component as either
of the first two. It cannot be with another triple, by
separation. If it meets a clover the term was already
discarded by (2). An isolated triplet contributes zero.
This excludes *both* spatial orientations.

For either temporal neighbor the two paths agree up to
one actual bond. Thus (5) of ordered tensors is exactly
the identity. The sum of both orientations is precisely
(6) there at $\mu=0$. All three carrier matrices have
then canceled by orientation preservation of the adjoint
action. This statement holds before any arm truncation
on interior anchors. Restore the discarded temporal
placements after this cancellation by (2) with no
triple carriers, at the same negligible cost. The test
now has no fine displacement at that triple.

## 4. The remaining integral

At each remaining direction and partner assignment replace
the independent $a^4$ sums at the ordinary contacts and at
the triples by physical integrals. With all clover positions
held fixed this costs at most $C a\|\Phi\|_{C^1}$ before
their sums, by the mesh estimate on the fixed compact box.
The polynomial bound following (2) absorbs the cost. Apply
[the signed density theorem (1)](wilson_magnetic_density_dec23.md)
to the $m'$ clovers with these integrated tests. Its seminorm
uses at most eight derivatives per remaining variable. After
all identifications and integrations it is bounded by
$C\|\Phi\|_{C^M}$ by the chain rule and the fixed box volume.
This proves the first line of (1), with all multisite
collisions retained. For the second use the inverse bound
$\mathcal A_s(1/H_\emptyset)\le2$ and
$\mathcal A_s(H_\emptyset-1)=o(1)$ of density §4.

In the interleaved tree the spatial-neighbor argument above
fails already for a fine move inside the last ternary cell.
The result for that tree is given separately.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
