# A single root across the periodic long direction of a Wilson cylinder

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14 and
C18 at D02–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December UTC. [Input](wilson_spatial_sum_target_dec23.md).
Use [displacements (1)–(4)](wilson_spatial_half_dec23.md)
and [cylinder transport (1)–(2)](wilson_cylinder_transport_dec22.md).

## 1. Two costs for the same half

Work in domain 2 of displacements, with the extra spin comparison
there. Thus for the cylinder of long period $L_1\ge L_*(N)$,
$N\mid L_1$, and three periods $N$, we may take **all**
$|m|\le1/2592$. A cube with $Z_2/Z_1\le2$ is included.
Keep the two transverse spatial axes $y,z$ for the electric
profiles in the following construction. Starting at the common
spatial root $o=(0,0,0)$, take the straight positive $x$
path to $(x,0,0)$ and follow a spatial tree in that layer.
Use $0\le x\le C_R/a<L_1-1$, in a lift after a translation.
Call the union of the first straight paths the spine.
There is **no displacement of an $x$ bond**. Each marked
spatial bond is transformed by (1) of displacements with the
whole new prefix in both generators. Its real inverse is
still triangular, with the unchanged spine given.

Use the projection $P$ on the kinetic cut with doubled spin at
$o$ at most $k$, total doubled spin on $I\setminus\{o\}$ at
most $k$, and invariance elsewhere, for any finite $I$ containing
$o$. Write $d_l=\prod_v(l_v+1)$ for a list $l$ of doubled
spins on $I\setminus\{o\}$, with sum $|l|$. Put
$$
       D=\sum_{\substack{|l|\le k\\{\rm lists}}}d_l^2
                \le (k+1)4^k(1+|I|)^k .
$$
Indeed a list of total $j$ can be specified by an ordered choice
of $j$ locations and $l_v+1\le2^{l_v}$. Let $G=\lceil\beta(\log N)^2\rceil$.
For the half of displacements (3), with complex argument
$\zeta=c+{\rm i}u$ and $\max_e |u|d_e\le1$, one has
$$
 \boxed{\displaystyle
 \|C_\zeta WK^{1/2}P\|_{2N}
 \le (C_k' D Z_1)^{1/(2N)}
      \exp\!\left(C_J\beta u^2\sum_{e\ {\rm bonds}}d_e^2\right)
 \begin{cases}
   1 & \text{all displacements at }x\ge G,\\
   C_k' & \text{arbitrary displacements}.
 \end{cases}}                                                       \tag{1}
$$
Here $C_k'$ depends only on the fixed charge cap and the fixed
input constants, and is distinct from the Casimir $C_k$.
The second option suffices on a bounded number of time slices.
Paying it through a physical time interval would leave an
uncontrolled exponential.

## 2. Separate the common root before the auxiliary trace

Follow displacements §4 through the real substitution and
removal of the scalar spatial ratio, which can involve more
than one layer. Call the resulting half without projection
$H$. At every site except $o$ this half intertwines the input
and output rotations. Indeed the entire prefix transforms
only at $o$ and its endpoint, the endpoint acts by conjugation
on the two-sided changes, and all intermediate rotations cancel.
The inverse real substitution and the enlarged real lift have
the same equivariance away from $o$. Thus $H^\dagger H$
commutes with every simultaneous rotation off $o$.

Use the heat majorization of displacements §3 **only at $o$**,
with time $\tau=1/N$ in the first case of (1) and $\tau=1$
in the second. Its log cost in the $2N$th power is $N\tau C_k$.
The other factor of $P$ commutes with the heat and $H^\dagger H$.
Therefore in the cyclic power all occurrences of that factor
collapse to a single projection. On expanding the permitted
lists the temporal integrals in the resulting trace have
precisely the following weights in addition to the real
physical integrand and the continued kinetic ratios:
$$
 \prod_{t\ {\rm cyclic\ times}}h_\tau(V_{t,o})\,
       d_l\prod_{v\ne o}\overline{\chi_{l_v}
                         (V_{0,v}\cdots V_{N-1,v})}.                \tag{2}
$$
Here $V_{t,v}$ are the restored temporal links and $l_v=0$
outside $I$. To verify the formula, write the one off-root
projection as the Haar integral with character weights
$d_l\prod_v\overline{\chi_{l_v}}$. Replace its rotation at each
site by the ordered product of $N$ independent Haar rotations.
They commute past the real operator $H^\dagger H$ and the
root heat, so distribute one to each kinetic combination.
This gives (2), with inverse ordering if all links are
read oppositely. The characters are real and each holonomy
weight is gauge invariant. Each lies in a single $x$ layer.
Restoration of the original signed Fock integral and the
bounds on the remaining kinetic ratios hold as in
displacements §4. In particular the ratios in a given layer
depend outside that layer only on the real spatial spine
leading to it. This last dependence prevents applying the
separate layer averages of displacements §4 directly.

## 3. Rotated transfer with the spine fixed

In the real integral set the $x$ links in that spine to one
at **each** of the $N$ cyclic times. Use successive site
rotations starting from the identity at $x=0$, ending at
the last used layer, with identity elsewhere. At fixed spine
links the rotations act by Haar translations on every other
link. Equivariance off $o$ shows that the kernel ratios are
unchanged under this simultaneous change, including the
induced temporal link changes. The holonomies are invariant
and the root heat is untouched. The original real signed
measure is invariant. Hence the integrals of the old spine
links give one. Now every remaining kinetic ratio is a
scalar multiplication on its own $x$ layer. For their product
use the separate bounds of displacements §4, whose product is
$$
                \exp(C\beta N u^2\sum_{e\ {\rm bonds}}d_e^2).        \tag{3}
$$
For the characters including $d_l$ take the product bound
$d_l^2$. Keep their invariance in applying this bound.

In transfer along $x$ this change omits the site projections
on precisely the $N$ sites $(t,0,0)$ of each spine transition.
This follows by the same temporal-gauge kernel formula with
the axes exchanged. Write $T$ for the real positive spatially
centered transfer in $x$ before projection, with the original
time sign transverse, and $P_0$ for its neutral projection.
All exterior cuts still carry $P_0$ and the spin seam there
has fermion parity of norm one. At the interior cuts let
$P_j$ project onto the isotypic list $j$ on these $N$ sites
and invariants elsewhere. The actual unrestricted sum over
$j$ at a spine cut includes the trivial list. With
$\|\,\cdot\,\|_{L_1}$ the Schatten norm, cylinder transport
(2) gives
$$
 \begin{aligned}
   \|T P_j\|_{L_1}
      &\le Z_2^{1/L_1}d_j^{1/L_1}e^{-4c|j|/\beta},\\
   \left\|T\sum_{j\ {\rm lists}}P_j\right\|_{L_1}^{L_1}
      &\le Z_2(1-e^{-4c L_1/\beta})^{-2N}\le 2Z_2.                 \tag{4}
 \end{aligned}
$$
The dimension in the first line restores the whole isotypic
space from the singlet multiplicities. The second sums the
orthogonal blocks in the trace power, not their norms.
The estimates also apply on the cube by the same comparison
for the already antiperiodic transverse time sign.

For the second case of (1), (2) costs at most $H_1^N d_l^2$
where $H_1=h_1(1)$. Use (4), scalar suprema and Schatten
Hölder with $L_1$ steps. This gives $2Z_2$ times (3) and
that cost. Taking the $2N$th root of the sum over $l$ with
the heat majorization gives the second case. The product
of the $N$ short-time suprema for $\tau=1/N$ would not give
the first case.

## 4. Crossing the initial interval

For the first case let
$B(V)=\prod_{t\ {\rm cyclic\ times}}h_{1/N}(V_{t,o})$.
At the root layer its input is neutral from the exterior.
For any $j$ at the first spine cut, as a multiplication
between the indicated spaces,
$$
                      \|P_j B P_0\|\le d_j^2 H_1 .                 \tag{5}
$$
Indeed, on a neutral input $\psi$, applying the $N$-site
isotypic projector to $B\psi$ multiplies $\psi$ by the site
rotation average of $B$ with the $j$-character weights.
These have modulus at most $d_j^2$ and the remaining
average is (4) of displacements since $B\ge0$. The other
sites are unchanged. The estimate includes a neutral
output. Incoming and outgoing invariant character
multiplications preserve this calculation.

The first $G$ bonds of the spine see no change of list
because the intervening layers have only invariant
multiplications. Insert their common list $j$ once and
apply (5) and the first bound of (4) through the $G$ steps.
Beyond the initial interval keep the full second bound of
(4). The total extra list sum is at most
$$
 H_1\sum_{j\ {\rm lists}}d_j^{2+G/L_1}e^{-4cG|j|/\beta}
 \le H_1\left(
  \sum_{\substack{s\ge0\\{\rm doubled\ spins}}}
                  (s+1)^3 e^{-4c G s/\beta}\right)^N
 \le 2H_1 .                                                        \tag{6}
$$
Here $G\le L_1$, and $N e^{-4c(\log N)^2}\to0$. When there
are no marked bonds use the same empty segment by extending
the spine to $G$. The product of (3), $2Z_2$, $d_l^2$
and (6) bounds the resulting trace in modulus. Sum over $l$,
use $Z_2\le2Z_1$ and restore the global real-lift correction
and $e^{C_k}$ heat cost in the $2N$th power. This proves the
first case of (1). The suppression in (6) acts on the $x$
transfer sectors. No decay estimate for absolute Pfaffian
moments on the cylinder was invoked.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
