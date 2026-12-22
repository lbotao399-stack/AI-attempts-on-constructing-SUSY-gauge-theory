# Short components of the four-dimensional Wilson tree with local insertions

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at E07, E10, E12, D02 and D03. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.

## 1. The gauge variables and arm labels

Keep [the original cylinder and its path bound (1)–(3)](wilson_cylinder_transport_dec22.md),
**3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f**,
including $L_1\ge L_*(N)$, $Z_1$, the mass interval there and
$\beta/\log N$ in a compact positive interval. Let $b$ be a ternary
power dividing $N,L_1$, with at least two cells in every direction.
Take the [time-first tree §2](wilson_forest_graph_dec19.md),
**17336b63f6d519212d81c20df53a13e27271723e**. The corner-to-site
paths read ternary places downwards, using axes $0,1,2,3$ in this
order at each place. There are $d$ occurrences, a fixed integer,
each a triplet at its site transported back along that path with
the original signs. Allow repetitions, shared paths and arbitrary
positions.

Observe any list of distinct outgoing terminal gauge products $W$
of cardinality at most $N^{B_0}$, with $B_0$ fixed. When observing
any, take $b\ge\beta^3$. With no gauge observations $b\ge1$
suffices. For a signed reading with these variables retained let
$H$ be its density relative to their product probability Haar.
Use the Fourier sum of [thermal grid §2](wilson_thermal_grid_dec20.md)
including the zero list:
$$
 \mathcal A_s(H)=
 \sum_{l\ {\rm lists}}\!
   \left(\prod_{e\ {\rm observed}} (1+l_e)^{1+s}\right)
 \sum_{i,j\ {\rm entries}}\!
 \left|\int H(W)\prod_{e\ {\rm observed}}
          \overline{D_{l_e}(W_e)_{i_e j_e}}\,dW\right| .             \tag{1}
$$
Here $s$ is a fixed nonnegative integer, $l_e$ is doubled spin
and $D_{l_e}$ its unitary matrix. Scalar readings use absolute
value. Suprema of densities are bounded by (1) by inversion.
Continuity at a finite cutoff follows by solving one fine link
on each observed product, even with all accompanying polynomial
insertions and singular fermion matrices.

At the sites the occurrences can be ordinary fields, curvature
replacements, or open adjoint indices in local coefficients. In
addition allow a fixed number of original site gluinos and entries
of fundamental links and inverses in bounded-degree local polynomials.
All these coefficients taken together are gauge covariant with
exactly the $d$ indicated site indices, before contraction with
the paths. Thus for instance the components of a differentiated
local gauge singlet must be taken together at this stage. The
number of local terms and the sum of their absolute coefficients
are bounded, with any explicit physical and coupling powers
taken outside. No placement restriction relative to the tree
is imposed.

For each Fourier entry, Haar average the external tensor at the
terminal roots by the independent changes of gauge frame of the
full signed integral. This inserts orthogonal projections, of
norm at most one. Use [the arm decomposition §§2–3](wilson_holonomy_forest_dec21.md),
**693a28be94790e88b69c76b8a05f3e9811a6d111**, on the paths and
nontrivial terminal products, keeping the terminal roots identified.
Split at branches, ends and occurrences. Along an arm move all
representations to a common orientation using duals, then decompose
their tensor product. An arm carrying $p$ triplets and terminal
label $l$ (zero if absent) has output $k$ with
$\max(0,l-2p)\le k\le l+2p$. Discard arms with $k=0$ after
keeping their endpoint tensors. Put
$$
          \Lambda=\sum_{\rm active\ arms} k\,(\text{length}) .
$$
All changes of basis, endpoint index sums, multiplicities,
the Fourier weights in (1) and its entry counts cost at most
$$
                C\prod_{e:\ l_e>0\ {\rm observed}}
                            C(1+l_e)^C .                            \tag{2}
$$
Indeed there are at most $C_d$ arms in any cell and at most a
constant per edge in empty cells. At bounded $d$ each fused dimension
is at most $3^d(1+l)$, and even a root incident to different
observed edges has at most eight such neighbors. The total number
of nonempty cells from occurrences is at most $d$. These statements
also bound the number of label choices by the same form.

## 2. Local polynomials and the odd link variation

For a term of §1 the numerical price after division by $Z_1$ is
bounded by (2) times
$$
                        C e^{-c\Lambda/\beta} .                     \tag{3}
$$
Expand local polynomials **after** the site and root contractions
above. Split the active arms at every exceptional bond used by the
local factors. There are only boundedly many such bonds. Fuse on
each of them the extra matrices with the original, writing inverses
as dual matrices with reversed indices. If its previous label was
$k$, the new one is at least $k$ minus the total added degree on
that bond. At a new bond the previous label was zero. The total
loss in weighted length is bounded, including when some new labels
are zero. All additional matrix costs have the form (2). The other
pieces are subarms with the same monotonicity and longest-piece
bound of forest graph (3). Single bonds qualify too. Apply cylinder
(3) once to the disjoint pieces, including all ordered site rows.
This proves (3) with the original divisor. In particular a long
unobserved side is never counted.

A second version applies the odd link variation of
[the original action (15),(16)](../stage30_20261124/wilson/ward/current_and_ward.md)
to the full gauge dependence of an insertion including its Fourier
matrices, with bounded parameter. It costs at most the additional
factor $C g (1+\Lambda)$ in (3) for bounded local polynomials of
fixed degree. To see this, the variation commutes with simultaneous
site gauge transformations with the parameter held fixed. Thus
one may first project the tensors and fuse the complete paths.
The differentiated identity on a trivial arm is zero, since the
basis changes and intertwiners are constant. At a bond on an active
arm the variation of the representation matrix is a sum of left
and right generator insertions. The right insertion follows by
moving the transported endpoint through that same matrix, using
equivariance of the derived representation. Each generator costs
at most $C k$ for doubled spin $k$ and the new original gluino
is at one of the two ends. Split there with the same $k$ on
the nonempty parts. Index sums on this additional split can be
included by increasing the exponent in (2). Sum the costs over
the active bonds. Local hits give the constant term. The variation
of a site gluino instead replaces it by the covariant clover,
at cost $C/g$ and no length factor. The same argument applies to
conjugate and inverse entries by the real differential of the group
representation extended linearly to the odd coefficients.

The link variation here is of the **whole** gauge-dependent
expression. Individually differentiating selected copies before
a cancellation on a shared bond would not give this estimate by
the same argument.

## 3. Removing the long part

Put $H_0=\beta^{5/2}$. The contribution of $\Lambda>H_0$ to
(1) is $O(N^{-B})$ for every fixed $B>0$, even after multiplying
by any fixed polynomial in $N$. In fact reserve a third of (3)
for this bound, using $H_0/\beta=\beta^{3/2}$, and absorb any
one variation price by another third. Every nonzero $l$ on an
edge with origin in a cell free of occurrences costs at least
$bl$ in $\Lambda$. At an occupied origin every $l>4d$ costs
at least $bl/2$. Thus summing (2) with the last third of (3)
costs at most
$$
                    C\big(1+C e^{-c'b/\beta}\big)^{N^{B_0}} .
$$
The remaining bounded labels have at most $4d$ possible edges.
This is bounded uniformly when there are observations. Without
them there is no such product. The estimate applies for each
fixed placement, so any polynomial count of local positions and
explicit physical coefficients is allowed.

## 4. Counting the short part

For $\Lambda\le H_0$ only bounded labels at origins containing
occurrences can be nonzero. At fixed placements their number of
choices and the entire cost (2) are uniformly bounded.

Include isolated occurrence vertices in the graph of active bonds.
This graph is a forest. With no observed edges this follows within
each cell from the prefix property. With observations, a cycle
would have to visit two distinct roots. Indeed in each cell with
the outgoing ends still separate the full graph is a tree, and
its distinct attachment vertices are the cell root and its four
distinct next roots. On identifying the common vertices only
roots are joined. Since the distance between different roots
is at least $b>H_0$, a short cycle is impossible. This includes
two opposite edges of a period of two cells.

Every nonempty component must contain **at least two occurrences**.
At a nonroot the arm tensors, including the external triplet
legs there, are intertwiners. At a root the projected tensor is
invariant as well. After omitting trivial arms a leaf without
an occurrence would require a vector fixed by a nontrivial
irreducible representation. This is impossible. So is an isolated
site carrying just one triplet. An isolated vertex carrying no
occurrences is ignored. The rule is for the graph before expanding
the local coefficients, and before applying any variation in §2.
It still holds for the derivative of the projected tensor because
a zero constant intertwiner differentiates to zero.

Suppose $p$ of the occurrences move independently in a compact
physical box containing at most $C a^{-4}$ fine sites, where $a$
is the spacing. Let $h$ others be fixed, including repetitions.
If $q>0$, also put $q$ occurrences within one lattice step of a
single moving anchor in that box, in a fixed offset pattern.
At $q=0$ there is no such anchor. Set $d=p+h+q$. For $q\le1$
the number of placements of the moving data is at most
$$
              C (1+H_0)^{4d}
                       a^{-4\lfloor(p+q)/2\rfloor}.                 \tag{4}
$$
If $h=1$ and $p+q\ge1$, replace the floor by
$\lfloor(p+q-1)/2\rfloor$. If $d=1$ the short part is empty.
Indeed, partition the occurrences into their components in
boundedly many ways. Every fixed component fixes a reference
position. In any component without fixed data choose its first
position at cost $C a^{-4}$. It uses at least two moving labels.
Every other position lies within graph distance $H_0$ of the
reference, with at most $C(1+H_0)^4$ choices. A sole fixed occurrence
uses at least one of the moving labels in its own component.
For $q=1$ the offset determines the anchor.

For $q\ge2$ choose the anchor first. This gives at most
$$
                    C(1+H_0)^{4p}
                         a^{-4(1+\lfloor p/2\rfloor)} .             \tag{5}
$$
In particular there is **no** factor growing with $\beta$ when
$p=0$ here. For the bounds one can count the actual positions
without guessing any tree geometry. A given tuple determines its
tree, and only boundedly many short Fourier and fusion choices
are then possible.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
