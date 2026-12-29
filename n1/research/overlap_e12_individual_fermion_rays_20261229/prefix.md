# Equal anchors with one marked transporter

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6abc79158a784995d0b6afee2e4951145145b5cd).

Use [Cuts](cuts.md) and [Witness §§1–5](witness.md).
After the power gains there it remains to consider intact
passive ray pairs with common anchor and endpoint. If no
such pair is varied, contract all of them exactly and use
the prior estimate for the nonray list. This section proves
that a tangent on **one** member of such a pair costs at most
$C_{t,d} y^{-2/5}$ in full coefficient variation. There is
no cancellation with a tangent on the other member in the
bound.

## 1. A common suffix cancels

Let $R=UL$ be the transport from the terminal to the
anchor, split at the generator, with $U$ the part next
to the anchor. Ignore the prescribed spin factors in the
color algebra only. For a left generator $J$ the two
possible individual products are
$$
      (UJL)R^T=UJU^T,\qquad R(UJL)^T=-UJU^T .
$$
The generator is skew. On a reversed bond
$X(g^{-1})=-g^{-1}(Xg)g^{-1}$ gives the signed conjugated
generator. The path can be read outwards for counting the
prefix $U$. Include the actual bond on its required side
and leave both choices of velocity endpoint as prescribed.
See [Common.lean](Common.lean).
The equation-hit removal has already been made, so the
velocity here is the actual $v(\lambda)$ and has one
original fine letter. There is no new independent product
at any common link.

The paired sites contribute a product of deterministic
profiles times $a^4$ per site with bounded total absolute
mass. This is also the case if the equation member is
marked, by the surviving left derivative of
[Shift (6)](../overlap_adjoint_20261205/overlap_marked_shift_dec29.md).
All other ray pairs now reduce to constants. Denote the
variable terminal of the marked pair by $X$ and its fixed
anchor by $Y$.

## 2. Truncate at polynomially many early ticks

Let $J_*=\lceil y^2\rceil$ and $\eta=1/M_0$ as in Witness.
Eventually $J_*<M_0/3$. Remove the following set of $X$.

* Fewer than two components of $X-Y$ exceed
  $100a M_0 D_*$ in absolute value.
* In a tick $2\le k\le J_*$ some run line agrees
  with a parallel line in the original fixed observation
  graph, including its nonaxial segments, grid reads and
  descents. Include the bounded number of periodic lifts.

At these early ticks every transverse affine coefficient
of $X$ is at least $1/M_0$. For each fixed line the three
restrictions therefore cost at most $C(a M_0)^3$ of
physical volume. The graph has at most $P_y M_0$ lines.
Counting all selected ticks and including the first item
gives volume at most
$$
         P_y\big((a M_0)^3+a^3 M_0^4\big)\le P_y a^2 .              \tag{1}
$$
The weight of the common site is $O(a^4)$, so Witness
§§1–3 with $q=0$ and the worst $a^{-1/2}$ pay this
exception. The letter $q$ here counts free ray terminals,
as in Witness.

At every other $X$, in one large direction the selected
runs have length at least $100D_*-2$ in bonds and distinct
parallel lines. All other **variable** nonray elementary
walks together have $O_d(1+y)$ straight runs at fixed sites.
This uses the fixed degree and the actual digit rule,
including passive prefixes and the bounded runs of gauge
stencils. For $y$ sufficiently large at least one of the
selected runs is free of all these walks. This selection
may be made after fixing the other positions.

For a tangent strictly later than tick $J_*$ the free run
lies in $U$. One Haar replacement on it, away from the
specified microscopic windows and velocity link, annihilates
$UJU^T$. Indeed both appearances use the **same** rotation
and the conjugacy average of a skew adjoint generator is
zero. This is also (2) of [Cuts](cuts.md) or the elementary
four-rotation average there. Use the original marginal with
the actual velocity. This discards the entire later part with
negligible error. On the remaining part impose only the
early cutoff, not the auxiliary choice of free run.

Consequently the only tangent still to be estimated is on
a path of at most $4J_*$ straight runs, lying in the ball
about the fixed anchor of physical radius
$$
                       C_d(J_*/M_0+a).                              \tag{2}
$$
Its **number of bonds** could still grow much faster than
any polynomial in $y$. This is why the position and norm
estimates below are needed.

## 3. A single remaining ordinary

The new prefix has polynomially many straight runs.
One may now use
[Networks §4](../overlap_adjoint_20261205/overlap_measured_networks_dec27.md)
to remove the nonaxial polygonal representatives. The
$O(y^2)$ additional runs cannot block all their interior
parameter runs. Apply the original position tests before
any flag restriction. With $m,r$ of Witness, $r>0$ or
$m\ge2$ pays by (1) there. At $m=r=0$ the lone velocity
pays by
[Estimates §1](../overlap_adjoint_20261205/overlap_tree_estimates_dec29.md).
As in that argument, at fixed sites only polynomially
many tangent bonds survive through-interval replacement.

Let $m=1$, $r=0$ and denote the remaining ordinary site
by $w$ of side $h$. No other occurrence is marked. The
velocity price with this ordinary field is
$C y^{-1/2}$ by
[Marked transport (3)](../overlap_adjoint_20261205/overlap_marked_transport_dec29.md).
Set $H=H_N$ of
[Means (5)](../overlap_adjoint_20261205/overlap_shrinking_means_dec29.md)
and $K=H^{1/4}$.

For $h\ge K$ use Estimates §§1–3. A reverse arrow into a
cut on the prefix, or to one of its turns, is covered by
the same projection onto a run. The through-interval and
terminal tests and every transverse strip exclusion there
allow polynomially many specified straight intervals. In
particular, after positioning at fixed widths, any loss
of a fixed inverse power of $K$ pays this increase.
On the surviving sites keep the actual pair masses. At
each fixed $w$ the sum along the prefix of the two-letter
bound satisfies Estimates (3). It uses only the monotone
ball count, valid for all choices of signs on the lifted
axes. Equivalently the endpoint count in a ball of radius
$R$ is $O(R+1)$. A fine half contact at $w$ has bounded
multiplicity. On the unflagged part this gives at most
$$
        C_{t,d} y^{-1/2+2\cdot10^{-9}} S_N^{b'},
               \qquad S_N=\exp((\log\log y)^2),                    \tag{3}
$$
times the product of pair masses, where $b'$ bounds the
number of clovers. For a flag use the polynomial remaining
bond count and the one-event estimate of
[Variation (1)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md).
A column going to the retained output pays even the full
length, by Variation (7). Thus Estimates (4) holds.

## 4. One short ordinary on the growing graph

For $h<K$ the ordinary is a tree. Fix its site first.
Reduce the clovers to disjoint reciprocal pairs at equal
sites as in Estimates §4. The free short-site sum costs
at most $h^2$ and the clover losses still leave at least
$H^{-1}K^3=H^{-1/4}$ before polynomial factors. Keep
all passive tree matches as actual walks.

For $y^{100}<h<K$, use
[Short singleton §1](../overlap_adjoint_20261205/overlap_tree_singleton_dec29.md)
and [Frames §2](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md).
Here are explicit counts allowing the added prefix.
After removing the nonaxial representatives there are
at most $C_{t,d}(1+y)^{13}$ straight pieces, including
all fixed grid descents. An end witness gives at most
$C_{t,d}(1+y)^{13+24}$ sites $w$. At fixed sites, the
$O(y^2)$ selected runs have at most
$C_{t,d}(1+y)^{2+13+6}$ possible tangent bonds after the
interior test. The product has exponent $58$. If the
only witness used is the variable cut, count its bonds
in the enlarged short cell first, at most
$C(1+y)^2(h+D_*+1)$, and then at most $C(1+y)^{24}$
sites per bond. Including $h^{-2}$ these give a bound
$C_{t,d}(1+y)^{60}/h$. Even the cost $C_{t,d}(1+y)^6$
of summing singleton grid root weights is harmless after
summing the geometric tail $h>y^{100}$. The clover
factors on the retained positions use (3) and the flag
estimate, as before.

For $h\le y^{100}$ write $Z$ for the tree root, $z$ for
a velocity site, $R=\lceil y^{300}\rceil$ and
$p_0=3/2-10^{-9}$. This is a tangent on a **different**
fixed path for the $w$ sum. Use Short singleton (1),
including the periodic cap, to obtain
$$
 h^{-2}\!\sum_{w\in I(h,Z)}\sum_z
       \min\{M_{t,N},1+d(z,w)\}^{-2p_0}
                 \le C_{t,d} h^{3-2p_0}\le C_{t,d}y^{200\cdot10^{-9}}.
                                                                    \tag{4}
$$
The sum includes the selected velocity endpoint convention
and $d(z,w)$ here denotes fine periodic maximum distance.
The proof of that bound uses the same monotone ball count
as §3. At equality the fine half contact again obeys (4).

The root may coincide with another label root, a fixed
polygon endpoint, a retained site, the anchor or a bounded
number of fixed exposed ends. Apart from those choices it
must belong to the moving grid. **At most one** moving
grid vertex can be within distance $R$ of the prefix
in fine units. Indeed by (2) all such vertices lie within
physical radius $C_d(J_*/M_0+a)+aR=o(y^{-3})$ of $Y$,
whereas the grid spacing is at least $y^{-3}$. Include a
bounded multiple of $ah$ if using the cell instead of the
root. Use (4) for this one extra root and the bounded list.

For every other grid root $d(z,w)>R/2$. Use the tail of
[Grid (2)](../overlap_adjoint_20261205/overlap_frame_grid_dec29.md), valid by
the same monotone count, at cost
$$
          C h^2\big(R^{1-2p_0}+(1+n)M_{t,N}^{-2p_0}\big).
$$
The power from $h^2$, the grid square budget and the
first term is at most $200+6+300(1-2p_0)<-393$.
The second term has a positive spacing gain. Use flags
only after the polynomial fixed-site cut test. Output
columns again pay for the full length. The argument
requires no pointwise bound on the short tree coefficient.
See [Anchor.lean](Anchor.lean).

## 5. Width sums

The marked ray pair has bounded total mass in $X$, with
a fixed anchor. All other ray entries still present are
unchanged identity entries at equal anchors. For nonray
pairs keep their $p(h,k)$ factors from Estimates (5)–(6).
Use the two bounds there, one by summing directly over
intersecting cells and one by retaining the root restrictions
and summing on the original equal-root classes. In the
short-row case retain its width norm. In the direct bound
sum its root last over the above finite list, which includes
the other chosen label roots. For the distant grid roots
and the intermediate short widths the explicit polynomial
payments in §4 suffice. On the other terms the lesser of the
two bounds loses only fixed powers of $1+\log(2+y)$ after
the width sums, exactly as in Estimates §5. The short
widths at most $y^{100}$ have only logarithmically many
choices. The anchor is fixed also for the root tests on
the original variation with the common suffix cancelled.

Together (3)–(4), the arbitrary inverse powers on the
flagged parts and $S_N^{b'}=y^{o(1)}$ give the claimed
$C_{t,d}y^{-2/5}$ separately on each marked ray transport.
No current normalization or determinant has been changed.
