# Replacing a cube at the price of its tangential curvature

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Input, target and conventions](overlap_collar_energy_target_dec23.md).
Use [the boundary gauges (3) and (4)](overlap_cover_gauges_dec23.md).

## 1. An extension with fixed boundary links

In the grid cube $[-r,r]^4$, with $r$ a dyadic integer, keep the
links in the boundary fixed. Let $E_\partial$ be the sum of the
deficits of all tangential boundary faces. There exist fixed
$C,r_0,\delta_0>0$ such that for $r\ge r_0$ and
$E_\partial\le\delta_0$ one can assign every other edge so that
$$
 \boxed{\displaystyle
   \sum_{f\ {\rm nontangential\ faces}} E_f^{\rm new}
                 \le C r E_\partial,\qquad
   E_f^{\rm new}\le s_*/4
                 \quad\text{on each such face}.}                  \tag{1}
$$
Here nontangential means **all** faces of the cube not contained in
the boundary, including faces entirely in the interior. Every changed
edge has at least one endpoint in the strict interior. In a grid
without identifications within the cube, every incident face is
among those in (1), with no exterior change.

Write $z$ for a vertex and $d(z)=r-|z|_\infty$ for its depth.
For $d(z)\le r/2$ project to the boundary by rounding
$r z/|z|_\infty$ coordinatewise to the nearest integer with fixed
tie breaking. Write $\pi(z)$ for this vertex. The projection fixes
the boundary, adjacent images have bounded distance, and the number
of preimages of a boundary vertex at any one depth is bounded.
Indeed at fixed depth the real dilation is at least one. Join
adjacent images by boundary paths of bounded length as in
[the chart construction §1](overlap_cover_gauges_dec23.md), choosing
the physical edge itself on the boundary and reversal in reverse
order. The paths can be empty. A projected unit square then bounds a
bounded number of boundary squares within bounded distance, by the
same clamping argument. This holds across changes of maximizing
coordinate. At one depth (counting by minimum vertex depth) the
multiplicity of all paths and fillings is bounded.

Work in the indicated boundary gauge and denote its angles by
$|A_e|$. Use the function $l$ of the cover construction in case (3)
there and constant $l=c_0 r$ in case (4), with $c_0<1/8$.
In case (3) the minimum scale is at least
$$
                     \min(c_0 r,\epsilon^2/E_\partial)
$$
by the total curvature bound. The fraction is interpreted as infinite
at zero. Thus every scale can be required as large as a fixed constant
by the choices of $r_0,\delta_0$. In case (3) every boundary angle
near a chart of scale $l_j$ is at most $C l_j^{-1/2}$, and in case
(4) all are bounded by $C\sqrt{E_\partial}$. For the first bound,
cover each starting point by a chart with comparable scale.
Choose $r_0$ large and $\delta_0$ small so that every path product
$P_{xy}$ along the specified projected paths is in a fixed small
angular chart. For $d(x),d(y)\le r/2$ put
$$
 t_x=(1-d(x)/l(\pi(x)))_+,\qquad
 U^{\rm new}_{xy}
       =\exp\!\left(\frac{t_x+t_y}{2}\log P_{xy}\right).             \tag{2}
$$
Use identity on the remaining edges. The transition to that prescription
is inside a region where $t=0$. The links on the boundary are exactly
the gauged incoming ones. Undo the boundary gauge, with arbitrary
extension to interior vertices. This proves exact matching even when
the chosen gauge has no small extension as a site function.

## 2. Summing the cost

For a face with at least one positive endpoint value of $t$, its
projected vertices are within bounded distance of one another.
Their scales are comparable to a common $l$, their depths at most
$C l$ and their $t$ differences at most $C/l$, by the Lipschitz
bound for the scale. Write $P_i$ for the four successive oriented
products and $t_i$ for their edge multipliers. For $X_i=\log P_i$,
expanding the two products in their actual order gives
$$
 \left|1-\prod_{i\ {\rm sides}}\exp(t_i X_i)\right|
   \le C\left(\left|1-\prod_{i\ {\rm sides}} P_i\right|
         +l^{-1}\sum_{i\ {\rm sides}} |X_i|
         +\sum_{i\ {\rm sides}} |X_i|^2\right).
$$
Indeed subtract $t_1$ times the deviation of the second product
from identity. The linear difference is
$\sum_{i\ {\rm sides}}(t_i-t_1)X_i$, and all remaining terms have
total degree at least two in a fixed chart. Norms here are
quaternion chords. Since their squares on group deviations equal
twice the deficit, the new deficit is bounded by
$$
 C\left(\sum_{p\ {\rm filling\ squares}}E_p+
           \sum_{e\ {\rm path\ edges}}
                      (l^{-2}|A_e|^2+|A_e|^4)\right).              \tag{3}
$$
In particular the pointwise cap in (1) follows on decreasing
$\delta_0$ and increasing $r_0$. Zero faces cost nothing.

In case (4) of the boundary estimate sum (3) at most $C r$ times
over the boundary, using the multiplicity bound and constant scale.
Hölder on $C r^3$ edges gives squared and fourth power sums at
most $C r^2 E_\partial$ and $C r E_\partial^2$, respectively.
The full cost is at most
$C(r E_\partial+r^2 E_\partial^2)\le C' r E_\partial$ for
$r E_\partial\le c_1$. For $r E_\partial> c_1$ use (3) of the
boundary estimate. A boundary face occurs at most $C r$ times
in the first sum. Charge each edge occurrence to a chart covering
the boundary edge start. It occurs at most $C l_j$ times, and the
squared and fourth power sums in this chart are bounded by
$C l_j$ and $C/l_j$ by Hölder on $C l_j^3$ edges.
The second sum therefore costs at most $C$ per chart, hence
$C(1+r E_\partial)\le C' r E_\partial$. This proves (1).

## 3. A scale at which energy must decrease

Fix a positive threshold $\tau<s_*$. Center the cubes at the
positive starting vertex of a face of deficit at least $\tau$.
Write $E(t)$ for the sum of the deficits inside the cube of radius
$t$, including its boundary. Suppose on a large dyadic scale $R$
that $E(R)\le C_* R^\eta$ for a fixed $C_*$ and a small positive
$\eta$ specified below. A radius between $R^{1/2}$ and $R$ can
be used to decrease the incident action. We give the selection
details because (1) was proved at dyadic radii.

First extend (1) to **all** large integer radii with the same
bounds up to a fixed constant. For the regular mesh used in
[cover (4)](overlap_cover_gauges_dec23.md), divide each coordinate
interval into $2/c_0$ equal pieces and round the endpoints to the
nearest integers by a common rule. The lengths lie between
$c_0 r-1$ and $c_0 r+1$. The mesh has the same combinatorial
squares, spanning tree, number of loops and uniformly bounded
path lengths in mesh steps. Weights of radius $2c_0 r$ have sum
bounded below since a nearest mesh center is at most
$(c_0 r+1)/2$ away. Every local chart used there still contains
the required common patch, and the estimates have the same bounds.
The variable cover, depth and projection in §§1–2 need no mesh
integrality.

For each dyadic $u\ge R^{1/2}$ with $2u\le R$, the tangential faces
at radii $u+1,\ldots,2u$ are disjoint, outside the cube of radius
$u$, so some radius $r$ there has
$$
         E_\partial(r)\le [E(2u)-E(u)]/u\le C_* R^{\eta-1/2}.
$$
Use $\eta<1/2$, so (1) applies for large $R$. The incident faces of
the changed edge set include every face in the cube of radius $u$.
The new cost is at most $2 C [E(2u)-E(u)]$. If it is greater than
$E(u)/2$ for every such $u$, then
$$
         E(R)\ge \tau (1+1/(4C))^{\lfloor(\log_2 R)/2\rfloor}.
$$
Choose once and for all
$$
               0<\eta<\min(1/2,\tfrac12\log_2(1+1/(4C))).
$$
This contradicts the assumed bound for large $R$. The selected
resampling uses at most $C R^4$ edges, contains the specified face
among its incident faces, has incident deficit at most half the
incoming sum and obeys the pointwise cap in (1). The threshold,
constants and $R$ are fixed before the torus size varies.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
