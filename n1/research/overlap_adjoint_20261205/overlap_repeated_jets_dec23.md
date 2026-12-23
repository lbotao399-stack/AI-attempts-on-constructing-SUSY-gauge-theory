# Covariant gluino differences and color transport in the overlap integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
D03 and the E14, E15 translation comparison. Input main
**fbb8e74b971acbcf3f4457bfbcd1b295072eddb4**, map 1.9.0.
Use [the November operators and positive mass laws](overlap_repeated_target_dec23.md)
and [the derivative probe](overlap_repeated_translation_dec23.md)
at **1c6b868163b1a6b6bc286437a49335a8c1c4e118**.
Work in [adjoint overlap research](./).

## 1. Fields and local corrections

The single mixed contact with independent paths loses every
nonzero fixed offset. Can one then drop all such offsets from
an invariant product of several gluinos? We keep the full
thermal law and the six runs of
[the physical probe §§1–2](overlap_edge_target_dec23.md),
including the last two runs of length at most $P=\lceil\beta^{14}\rceil$.
Use $\beta^{-1/4}\le m\le1$, the same $Z_m$ and the same literal
half-overlap operator $D_m$ in both the action and the equation.
This still has $m/a\to\infty$.

Use the fields of [overlap local products (1)](overlap_local_products_dec23.md)
including the original curvature and current normalizations,
arbitrary fixed numbers of the elementary and singlet spectators,
bounded terminal tests and the complete quadratic correction.
Add arbitrary fixed lists of invariant vertices of $q$ ordered
gluinos with **no** curvature on the new vertices. At each of
their slots use an ordered product of $r$ factors $T_\mu-1$
or $1-T_\mu^\dagger$ on the original gluino. The $T_\mu$ are
the actual adjoint shifts with the thermal spin sign in
[the full Wilson kernel (1)](covariant_translation_stress_dec09.md).
The orders can vary between slots. For total order $h$ at
the vertex use the site power $a^{4-3q/2-h}$.
No derivative order grows with the cutoff.

Use the **finite algebra only** of
[the slot prescription (1)–(5)](../november_majorana_transfer_20261201/wilson_repeated_jets_dec23.md)
at **e135b1b9fab783b10cc0226d06b65fa5c03e6c07**.
In particular a vertex is the original independent argument.
For the outer field subset sum use the actual skew overlap
polynomial $P$ of [current extension (1)](overlap_current_products_extension_dec23.md),
with its **negative** covariance sign and both endpoint shifts.
A loop sets the residual subset operator to zero. On a nontrivial
loop-free component with $e$ edges, $t$ vertices and $z$ singlet
vertices use identity for $j<0$ and otherwise subtract the
simultaneous Taylor polynomial of degree $j$ in the displacements
from the centroid, where
$$
                 j=3e+2z+
                    \sum_{i\ {\rm vertices}}h_i-4(t-1).
$$
This counts every order at the affected vertices.

Only on a full mixed assignment to a differentiated vertex,
take each positive-order equation partner at $Y=X+ad$ with
$X$ the physical anchor and $d$ the actual shift of that slot.
Subtract the test Taylor polynomial in $Y$ through $r-1$ at
$X$, keeping every other argument fixed. In the independent
prescription use the original six runs on **every** term.
In the common prescription, in one cell replace those mixed
transports by the common anchor transport and a coordinate
ordered short return to the anchor. Its outer matrix cancels
by the invariance of the tensor. If the assignment crosses
a cell face retain the independent prescription.
Each mixed pair uses **$-C^{-1}$** in equation-first spin order
before the slot spin map and the original site delta. The
finite correction on such a full assignment is the new
coefficient minus the original one. Sum over disjoint choices
including the empty one, correcting the remaining equations
by the original quadratic factor. Operations on field pairs
use the other slots. All signs count permutations of the
original exterior slots. Each new fully assigned term removes
at least two slots. Its finite inverse, factorization on
separated groups and consistency on nested chains follow by
the slot argument in the cited §2 with these signed matrices.
The extra diameter on a connected correction is bounded by
$C_Q a(\beta^5+H)$ for $Q$ gluino slots and total order $H$
over all vertices. Original outer paths are kept as external
data.

## 2. Reduction before the color projection

Put $k$ for the equation count and $d'$ for the independent
positions. Use the joint test norm of order $64(d'+Q+H+1)$
on fixed compact supports and terminal sup norm. After all
partial sums, the terms with any residual gluino have total
bound $C a\beta^D$ on the unit balls. The remaining terms
require $k=Q$. On those, for every slot replace the scaled
test remainder by
$$
                \frac1{r!}
                   \left.\frac{d^r}{du^r}
                      \Phi(\ldots,X+u d,\ldots)\right|_{u=0} .      \tag{1}
$$
For $r=0$ identify the arguments. Retain the actual signed
stencil coefficients and take the color moments in
[the six-run calculation](overlap_repeated_frames_dec23.md).
Use the bijection and exterior sign of local products §2,
the mixed signs above, the inverse color metric at ordinary
contacts and the original six-plane clover rule $K(p,q;0)$,
with zero for odd clover count. Use a four-volume integral per
undecked free vertex, ordinary contact and clover pair, and
product probability Haar for the terminal edges. The resulting
error is $o(1)$ uniformly on the indicated balls and masses.

Here is the estimate in this law. Perform the exact equation
derivatives first. By [segments §1](overlap_edge_segments_dec23.md)
replace every residual covariance by $P$ with a uniform
$C\beta^D e^{-c\beta^2}$ entry error. All powers and site
sums cost only a fixed power of $N$ with $\log N\le C\beta$.
Subset summation now gives the specified residual operator
on each final graph by the two finite cancellations above.
Each component with a remaining edge either vanishes by its
loop or has, up to polynomial factors, position and physical
weight cost
$$
     a^{4(t-1)-3e-2w-\sum_{i\ {\rm vertices}}h_i}
              = a^{-j+2(z-w)},
$$
where $w$ counts actual curvature decorations. Indeed every
equation fixes its own partner's site up to one of the listed
offsets. Following a spanning tree from a free position costs
only a polynomial because the remaining edges have range
$C\beta^5+2H$. The derivative loss here includes **all**
shifts on a partly assigned vertex. For $j\ge0$ the test
remainder gains $j+1$ powers up to polynomial factors. Otherwise
the count already leaves at least one power. The rule includes
two ordinary rows at $j=-1$.

Each fully assigned differentiated vertex saves exactly its
$h$ powers by the independent test remainders. Replacing the
scaled remainder by (1) costs one further power of $a$ at
each fixed stencil. Such vertices have remaining weight $a^4$.
All paths have norm one. At other fully assigned singlets the
identical six-run paths disappear from the invariant tensor,
leaving at most one transported clover at each. At fixed values
of all other positions sum these and the explicit clovers first.
The squared norm is bounded after gauge expectation by the
joint clover result at doubled degree in
[placements §4](overlap_edge_placements_dec23.md).
Use Cauchy–Schwarz in the positive mass law. This permits
arbitrary intersections with the fixed paths. The degree
bounds $3Q+3d'+H$ for the field remainders, $H+1$ for the
mixed expansion and $16d'+32$ for the doubled clover estimate
are covered by the stated norm. This proves the reduction
with no massless inverse integrability assumption.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
