# The original blocked gluino jointly with six physical clovers and terminal links

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at D01–D04 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December UTC.
Keep the [sequence and spin domains](wilson_magnetic_cells_target_dec23.md)
and the cell result [cells (1)–(2)](wilson_magnetic_cells_dec23.md).

## 1. Mixed path choices and the remaining gauge measure

Use the **original time-first interleaved ternary** transport
for both $D_W(m)\lambda$ and $\lambda$, as in
[the blocked row (1)](wilson_forest_graph_dec19.md),
blob **17336b63f6d519212d81c20df53a13e27271723e**.
Keep the spatial-then-time transport of cells §1 for
all clovers. The two trees need not be subtrees of one
tree. They share the same cell and root. In fact the
common assignment to the two odd tags can use any
positive coordinate-monotone paths from that root in
its cell with at most $C(1+\log b)$ straight pieces.
Use the same path on a given odd site for every position
in the word. This includes (1) there since at most four
moves are made per ternary place.

Observe any subset of at most $N^{B_0}$ distinct
terminal $b$-grid link products $W$, with fixed $B_0$.
This can be the full grid on a cube. Use the Fourier
norm $\mathcal A_s$ of [spacetime forest (1)](wilson_spacetime_forest_dec22.md),
blob **d90de782b464879a31b0d82470380e1d4d6e1453**,
for any fixed nonnegative integer $s$. Namely in
absolute summation of all coefficient entries a list of
doubled spins $l_e$ uses weight
$\prod_{e\ {\rm observed}}(1+l_e)^{1+s}$.
The Fourier coefficients are integrals against conjugate
matrix entries in the usual orthonormal weight bases.
Let $H(\Phi;W)$ be the corresponding physical density
with the insertions of cells §1 and these path choices,
relative to product probability Haar and divided by the
**same** signed vacuum $Z_1$. Denote the vacuum density
by $H_\emptyset(W)$. For every fixed order, support,
$s,B_0$ the test reading and its conditional ratio obey
$$
 \boxed{\begin{aligned}
    \mathcal A_s(H(\Phi;\cdot)-\mathcal J(\Phi))
                     &\le o(1)\mathcal T(\Phi),\\
    \mathcal A_s(H(\Phi;\cdot)/H_\emptyset-\mathcal J(\Phi))
                     &\le o(1)\mathcal T(\Phi).                    \tag{1}
 \end{aligned}}
$$
Here $\mathcal J$ is precisely the contact prescription
of cells §1. These are estimates after integrating all
remaining gauge variables and all fermions, with no
inverse of a fine-configuration Pfaffian. On arbitrarily
long cylinders only the stated observation count is
asserted.

## 2. A counting argument for the two different trees

Apply the polynomial equation identity first as in cells
§2. The matching sites cancel even with the new paths.
For the remaining $p'=l-k$ gluinos and $n$ clovers set
$r'=p'+n$. Call the $r'$ paths the carrier paths. We
will use only the straight-piece bound and monotonicity
in this step, also allowing those same more general
paths on the clovers. Put $B=\lceil\beta^5\rceil$.
At fixed positions an endpoint must be within lattice
maximum distance $2B$ of at least one of the following,
up to a negligible integrated error:

1. another carrier path, including its endpoints,
2. a cell root or a grid line of terminal bonds.

Use the lines of all the cells touching a fixed enlarged
support box for the second test, irrespective of whether
the products are observed. Their total length is $O(b)$.
If an endpoint fails both tests, the final $B$ bonds
of its path are present and disjoint from other paths
and terminal lines. A longest straight piece there has
length at least $c B/(1+\log b)$. Remove all possible
clover bonds of the fixed word. A remaining straight
piece of length at least $c_{r'}\beta^4$ is used once
in a nontrivial adjoint. Apply [strips (1)](wilson_cell_strips_dec22.md)
on it. This gives $e^{-c_{r'}\beta^3}$ in addition to
the polynomial costs checked in §3. It is negligible
after every position sum. When $B$ exceeds a path
length the endpoint is already near its root.

For each surviving endpoint choose one of the two
tests. In the first case direct an arrow from that label
to the other label. In the second direct it to a fixed
sink. There are boundedly many graphs. Along an arrow
between labels the four coordinates of the first site
are at most the corresponding coordinates of the
second plus $2B$, by monotonicity in a common lift.
Thus in a directed cycle of length $k'\ge2$ all
positions are within $2k' B$ in maximum distance of
each other. There are $O(b^4)$ choices for the first
member of a cycle and $O_{r'}((1+B)^4)$ for each
additional member. Outside the cycles start from the
sink or the already placed targets and follow arrows
in reverse. With its target fixed each preceding site
has at most $C b(1+B)^4$ choices, by the length of
the known path or the known grid lines. Path choices
are prescribed by the sites, not summed independently.

If $c$ is the number of cycles and $v$ the total number
of labels on them, the resulting bound after the site
powers, including the Fourier estimate of §3, is
$$
        C\beta^D b^{\,4c+r'-v-2r'-p'/2}\|\Phi\|_\infty
      = C\beta^D b^{-p'/2-(r'-v)-2(v-2c)}\|\Phi\|_\infty .           \tag{2}
$$
All fixed exponents $D$ here may depend on the number
of fields and the Fourier weight. Both subtracted
integers are nonnegative. In particular every nonzero
ordinary surplus has a vanishing bound in $\mathcal A_s$
even with distinct path systems. The count uses no
assumption that the union of those systems has no cycles.

## 3. Nonconstant terminal coefficients

Each observed edge starts in one cell and its $b$ bonds
lie on one terminal line. Different observed edges have
disjoint bonds. No path inside a different cell can
use those bonds. There are a bounded number of cells
meeting the fixed physical support with its bounded
enlargement. For their edges use the single-bond Fourier
estimate [strips (4)](wilson_cell_strips_dec22.md) if
necessary. Its $p_e$ is at most a constant depending on
$r'$ since each path is monotone and the number of
clover leaves is fixed. Take distinct marked bonds
on the different edges. For every exterior observation
use a free middle segment of length at least $b/4$.
The bounded set of nearby cells can include all
neighbors touched by clovers. Thus, also with any
selected segment in §2, the Fourier cost beyond the
bare clover factor $C_{r'}\beta^{n/2}$ is at most
$$
                 C\beta^D(1+C_s e^{-c b/\beta})^{N^{B_0}} .
$$
In particular it is polynomial in $\beta$. For the
sum over all nonzero exterior lists use the same bound
with one subtracted from the parenthesized power.
This gives a negligible error. Here the single-bond
replacements in the carriers leave deterministic
group matrices in the corresponding paths, allowed
in strips (1). At most a bounded number of edges require
that operation.

It remains to consider nonzero lists on the nearby
edges for $p'=0$, when every endpoint is in a
two-cycle in the argument of §2. If any endpoint has
a coordinate within $3B$ of the upper face of its
cell, its cycle has at most $C b^3(1+B)$ choices for
a first member by taking that endpoint first. This
gains $1/b$ up to powers of $\beta$ in (2). Otherwise
the last $B$ bonds of every observed edge are unused
by the carriers. Indeed reaching one requires reaching
that final coordinate inside its cell. After excluding
the bounded number of clover bonds there remains a free
straight segment of length at least $c_{r'} B$ per edge.
Apply strips §3 to obtain a negligible sum of all
nonzero lists. The empty occurrence case uses free
segments everywhere. As a result, for some fixed $D$,
$$
      \mathcal A_s\left(H-\int H\,dW\right)
                     \le C\beta^D b^{-1}\|\Phi\|_\infty             \tag{3}
$$
when $p'=0$. The notation in (3) integrates the
coefficient with positions already tested. For
$p'>0$ use (2), and for $k>l$ use the exact zero.

## 4. The conditional ratio

At $p'=0$ the constant coefficient is unchanged from
cells (2) since all odd paths have canceled. This and
(2)–(3) prove the first line of (1). For the vacuum,
free segments on every edge give
$$
 \mathcal A_s(H_\emptyset-1)
      \le (1+C_s e^{-c b/\beta})^{N^{B_0}}-1
                    \longrightarrow0 .
$$
A fixed leading constant on this difference can be
absorbed by decreasing $c$. Fourier inversion gives
a pointwise bound by the same norm, so this real
density is strictly positive for large $N$. In this
norm multiplication is submultiplicative by
[the matrix product proof §2](wilson_cell_contact_dec22.md),
blob **93e466628d1026cd67f595fbfc052c233607073e**.
Consequently the Neumann series in $1-H_\emptyset$
gives an inverse of norm at most two eventually.
Multiplying the first line of (1) and the bounded
scalar $\mathcal J$ by the appropriate inverse and
difference proves its second line.

The true interleaved paths here are for the odd tags.
An unsubtracted clover transported with every one of
the true interleaved digits is controlled by (2) when
there are unmatched gluinos and by (3) in the other
case. Its **constant** coefficient at even curvature
degree is not identified by that argument. The
unrestricted terminal source norm and Ward-critical
normalization remain separate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
