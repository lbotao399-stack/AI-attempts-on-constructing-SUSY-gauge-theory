# Uniform action decrease, including dense and winding clusters

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Input and target](overlap_collar_energy_target_dec23.md).

## 1. The replacement

Fix $0<\tau<s_*$. At every sufficiently large $N$, for each positive
face $f$ there is a list of nonempty sets $M$ of positive links.
For each size $k$ at most $\exp(C_\tau k)$ sets of size $k$ are
listed. For **every** admitted input $U$ with $E_f\ge\tau$, some
listed set touches $f$ and has the following property.
Write $I(M)$ for the union of its incident faces and $E_M(U)$ for
the sum of their deficits. There exists a replacement $Y$ agreeing
with $U$ off $M$ such that
$$
 \boxed{\displaystyle
   E_M(U)\ge c_\tau |M|,\qquad
   E_M(Y)\le \tfrac12 E_M(U),\qquad
   E_p(Y)\le s_*/4\quad(p\in I(M)).}                                \tag{1}
$$
All constants are independent of the periods, input field and
location. The list is independent of $U$. No small displacement or
fixed topological sector is required. Only the endpoints enter (1).

Take the exponent $\eta$ of [shell §3](overlap_shell_filling_dec23.md).
Fix a sufficiently large dyadic integer $R$ throughout what follows.
Use the tiles, global gauge and $D_0$ in
[cover (5)](overlap_cover_gauges_dec23.md). Call a tile a seed if its
assigned sum $E_Q$ is at least $R^\eta$. If there is no seed within
tile distance four of the starting tile of $f$, its centered cube of
radius $R$ has total deficit at most $9^4 R^\eta$. Use shell §3
with this fixed factor. It gives (1) with the first bound from
$|M|\le C R^4$ and $E_M(U)\ge\tau$. List the interiors of all the
corresponding integer cubes. There are at most $R$ choices.

## 2. Selecting a band

In the remaining case put $T=1+\log R$, $P=\lceil T^5\rceil$ and fix
an integer $J>10(D_0+30)$. Increase $R$ so that $P>100J$.
Join seeds of tile distance at most $4P$ and take the component
of a seed within distance four of the specified tile.
Let $H$ be its number of seeds. For $s\ge0$, let $\mathcal B_s$
be the tiles within tile distance $s$ of this component and write
$W_s$ for their assigned energy. Then
$$
 H R^\eta\le W_s\le C H(2s+1)^4 R^4,\qquad
            |\mathcal B_s|\le H(2s+1)^4.                           \tag{2}
$$
The upper bound counts each tile no more than the indicated cover,
and $E_p\le2$. No seed of another component occurs within $\mathcal B_P$.
All distances use the cyclic tile graph. The estimates cover a set
wrapping any number of directions or filling the torus.

For any fixed $\nu>0$ there is an $s=10+jJ$ with $j\ge0$,
$s+J\le P$ and
$$
             W_{s+J}-W_s\le \nu T^{-2} W_s .                       \tag{3}
$$
Otherwise $W_P\ge H R^\eta(1+\nu T^{-2})^{\lfloor(P-10)/J\rfloor}$.
For large $R$ the log growth is at least $c_{\nu,J} T^3$, whereas
(2) permits at most $C_J T$. Fix $\nu$ below as a function only
of the gauge and cap constants.

## 3. Large link angles in the chosen gauge

Use the gauge of cover (5), writing $|A_e|$ for its link angles.
Choose a fixed $\zeta>0$ so small that angle $\le4\zeta$ implies
deficit $\le s_*/4$. Flag the links with $|A_e|>\zeta$.
On tiles at component distances strictly between $s+D_0$ and
$s+J-D_0$, each tile has at most
$$
                     C_\zeta T^2(1+R^\eta)                         \tag{4}
$$
flag starts. Indeed every neighboring tile used in cover (5) is
without seeds. A flag includes large pure gauge jumps, even when
the incident plaquettes are small.

For a fine vertex take its maximum distance from the union of
vertex sets of the tiles $\mathcal B_{s+\lfloor J/2\rfloor}$,
meaning the minimum of the periodic maximum distances to these sets.
Call this $d(x)$ and put $t^0_e=\min(1,d(x)/R)$ at the positive
start $x$ of an edge. On any face the differences are at most $2/R$.
Only tiles just outside the union have an intermediate value.
More precisely any point outside at distance at most $3R$ from it
has tile distance from the union at most four, by the minimum side
length. These assertions also hold at a seam.

Join flags whose starts have fine maximum distance at most four.
Each flag component which meets the intermediate band or its
two-tile neighborhood has diameter less than $R/10$ for large
$R$. To see this for a point there, if a chain exits the ball of
radius $R/30$ around it, take a simple path to the first exit.
It has at least $R/120$ steps, but all its vertices are in the
union of a bounded number of tiles within the range of (4).
Their total number of flags is at most $C_\zeta T^2(1+R^\eta)$,
strictly less than $R/120$ eventually. In particular every component
on which the $t^0$ values cross $1/2$ has oscillation less than
$1/10$. One may use the entire region of tile distances within ten
of $s+\lfloor J/2\rfloor$ for this argument. If the inner union
fills the torus, all $t^0$ vanish.

Set $t_e$ equal to $t^0_e$ except on each flag and all edges of
its incident faces. Give these edges the common value zero if the
minimum $t^0$ on its flag component is below $1/2$, and one otherwise.
The assignments are compatible since intersecting edge lists join
the flags. In particular a face containing a flag has all multipliers
identical, either zero or one. A change from $t^0$ can occur only
within the middle band just described. Indeed a flag with
$t^0\in(0,1)$ is there, its entire component then stays within
$R/10$ of it, and a component without such a flag has constant
$t^0$ by the $4/R$ step bound. For that latter case its immediate
neighbors can differ only at the boundary of the transition.
Consequently every edge of a face assigned in $\mathcal B_s$
has multiplier zero and every edge starting outside
$\mathcal B_{s+J}$ has multiplier one.

## 4. Summing the changed plaquettes

Take $M=\{e:t_e<1\}$. In the chosen gauge use identity at zero
and the original link at one. On intermediate edges use
$\exp(t_e\log U_e)$ in this gauge. Such edges have angle at most
$\zeta$. Return to the original frames at all sites. Every face
of $I(M)$ containing a flag becomes flat. Any other incident face
has outgoing angle at most $4\zeta$. Thus the pointwise assertion
in (1) holds. Every incident face that is not made flat, and all
its edges, lie within ten tile layers of the middle. This follows
from the support of the changes to $t^0$, the two constant regions,
and unit face incidence.

For an unflagged face with these angles the expansion of
[shell (3)](overlap_shell_filling_dec23.md) with the original
four links gives
$$
       E_p(Y)\le C\left[E_p(U)+
       \sum_{e\ {\rm sides}}\big(|A_e|^4+
                 \operatorname{osc}_{p}(t)^2 |A_e|^2\big)\right].
$$
Here the oscillation is the largest difference among the four
edge multipliers. Where none were reset this costs at most $2/R$
in oscillation, so the last summand costs
$C(|A_e|^4+R^{-4})$. Otherwise the additional cost is bounded by
a constant per affected face. At most a fixed number are charged
to each flag in the middle band, and a flagged link contributes
at least $\zeta^4$ to the fourth power sum. Thus summing on the
middle band and using cover (5), with all enlarged tile lists
inside $\mathcal B_{s+J}\setminus\mathcal B_s$, gives
$$
 \begin{aligned}
 E_M(Y)&\le C_\zeta T^2
       \left[W_{s+J}-W_s+H(2P+1)^4\right]\\
       &\le C_\zeta\left[\nu+
                      \frac{T^2(2P+1)^4}{R^\eta}\right]W_s
        \le W_s/2 .
 \end{aligned}                                                       \tag{5}
$$
Here all unchanged faces are excluded from $I(M)$ when they have
no resampled side. Choose $\nu$ with $C_\zeta\nu\le1/4$, then
$R$ sufficiently large for every requirement. Since $E_M(U)\ge W_s$
and every face in $\mathcal B_s$ touches $M$, the prescribed face
is included. Moreover
$$
       H\le |M|\le C H(2P+1)^4 R^4,\qquad E_M(U)\ge H R^\eta .
$$
The lower bound on $|M|$ follows already from the links starting
in the seed tiles. This proves (1).

## 5. A field-independent list

For each seed set of size $H$ connected at range $4P$ and rooted
within four of the specified tile, list **all** subsets of links
starting in $\mathcal B_P$ with cardinality at least $H$.
There are at most $9^4(8P+1)^{8H}$ choices of rooted sets by
traversing a doubled spanning tree. For each there are at most
$2^{C H(2P+1)^4 R^4}$ subsets. Summing over $1\le H\le k$
and adding the cube choices proves the stated count. The proof
uses only existence of the auxiliary gauge. No determinant or
Haar Jacobian for choosing that gauge enters the resampling.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
