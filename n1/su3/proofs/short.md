# Resolving a fixed family of fields at a small scale

OpenAI Codex, 2027-01-01. We adapt [the interior-level argument,
§§1–3](../../research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md)
with the [sign correction, §2](../../research/overlap_adjoint_20261205/overlap_schedule_short_distance_review_supplement_dec26.md).
Here the scales are those of common, with the conventions of
protocol and the fields of extension. The comparison in this
note is to the integrated scalars of the actual SU(3) flow.

## 1. All single-label coordinates

At parity and upper weight $\bar w$ use
$\mathcal V_{\bar w}=\bigoplus_{w+|\gamma|\le\bar w} V_w$,
with profile multi-index $\gamma$, excluding the identity.
Include all the single-label columns, even those represented
externally by total derivatives in descendants. Give them
one common reference $r=r_{\bar w}$. At $s\ge r$ take
$a_r^4\mathcal D_s\mathcal L_{s,r}V$ with the divided profile
units of jetmaps. A component of smaller reference $r'$ has
here the image $(a_{r'}/a_r)^4\mathcal L_{r,r'}v$ with zero
padding before transport. The lower space is preserved
since the inverse of jetmaps (4) preserves the weight
filtration. Below $r$ transport the full vector linearly.
These are additional labels, with their own columns even
for a derivative. Their fixed-degree extensions use the
upper weight assigned to each vector, actual profile
derivatives and the same recursion. Jetlimits §§1–5 applies
verbatim on these enlarged finite-dimensional balls, using
the full $V_w$ of jets throughout. One more countable choice
keeps the original labels on a subsequence.

Use interior $q$ and put
\[
 Z_q=1+\log\log y_q,\quad P_q=\exp Z_q^3,\quad K=\lceil Z_q^5\rceil,
 \qquad \epsilon_q=\exp(-Z_q^4).
\]
Require index $j$, $L=L(j)$ and $h(j)$ constant through
$[q-4K,q+4K]$. Such $q$ occur on arbitrarily late plateaus
by common §1, for example near the square of the entrance
$y$. Take every pre-ratio constant in the following estimates
$\le L^{1/600}$, including finite products used in linear
estimates. Impose the fixed-ratio delays for each fixed number
of labels, upper weight, support size and reciprocal of
positive separation through index $j$. This is a finite
list of bounds. For any fixed $\eta>0$ and large $q$,
\[
    P_s\le P_q\ (s\le q),\qquad P_s\le P_q M_{q,s}^\eta\ (s\ge q)
\]
by differentiating $\log P$ in $\log M$ with
$y_s=y_q+33\log M_{q,s}/(4\pi^2)$ above $q$. Any fixed
product of the local costs used below fits $P_s^C$ by
orderstep (1).

Write $B_q$ for the diagonal $b_q^{-2|\gamma|}$ at $q$.
For $O^{[q]}(V;f)$ take $\mathcal D_s\mathcal L_{s,q} B_qV$
at $s\ge q$, so derivatives at $q$ are in units $a_q$.
It equals the reference label on
$a_r^{-4}\mathcal L_{q,r}^{-1}B_q V$ by composition,
for the single field and on separated supports. Each
of these finite matrices and inverses is bounded at fixed
$q$ uniformly in $N,d$ by jetmaps (3)–(5). Select their
limits and the fitted $\beta_q$ simultaneously. For
$k$ such fields take profiles $f_i^{(q)}(x)=
f_i((x-z_q)/a_q)$ on a fixed compact lifted unit-scale
box, with pairwise separation at least $2\delta_1>0$ in
these scaled coordinates. Use unit vectors and unit
$C^R$ norms, $R$ of whole §3 increased by $\lceil\bar w\rceil$.
Constants include these fixed data and are uniform in the
center $z_q$. The reference change concerns the separated
readings. It imposes no identification of diagonal prescriptions
at different truncations of the reference space.

## 2. Separated arrays

Let $A_s(I)$ be the evaluated arrays and $W_s(I)$ their
new scalar increments in extension §1, with singleton
scalars removed at the indicated placements. Use $|\cdot|$
on the per-anchor norm at cover exponent two and $|\cdot|_1$
on its sum over roots. Put $c_w=(\bar w-4)_++1/2$. Then
\[
\begin{array}{ll}
 |A_s(i)|+M_{q,s}^{-4}|A_s(i)|_1\le P_q^C M_{q,s}^{c_w}
                                                        &s\ge q,\\
 |A_s(I)|+|W_s(I)|\le P_q^C
                                                        &s\ge q,\ |I|\ge2,\\
 |A_s(I)|+|W_s(I)|\le e^{-E_s},\quad E_s=c M_{q,s}^{19/20}/b_q
                                                  &s\ge q+K_0,\ |I|\ge2,\\
 |A_s(I)|_1+|W_s(I)|_1\le P_q^C M_{s,q}^{-29/10}         &s<q ,
\end{array}                                                        \tag{1}
\]
where $K_0\le C Z_q$. Bounds allow any fixed additional
output cover reserve, chosen before taking ratios.

Indeed the singleton inverse product costs at most
$M_{q,s}^{\bar w-4+1/(100j)}$ by the last bound in jetmaps.
The endpoint and profile costs are bounded by
$P_s^C(1+\rho_s/a_q)^R$ and can be absorbed by §1. A
cover of size $n$ meeting the support starts within
$C(a_q+n b_s a_s)$ of $z_q$, giving the additional
$P_q^C M_{q,s}^4$ after using a spare cover unit and a
smaller initial loss. For multiple labels the evaluated
starting contact and all diagonal lifts vanish. Use
extension §4, with $b_s\le C b_q M_{q,s}^{1/20}$
from the logarithmic increment. Thus $n\ge4E_s$ when
$c$ is small relative to $\delta_1$. Before this gain
the sum at one site costs
\[
 C_{J_{s+1}} L_{s+1}|A_{s+1}(I)|+
 \sum_{\pi:\,|\pi|\ge2}p_s^{|\pi|-1}\prod_{B\in\pi}|A_{s+1}(B)|
\]
by jets (1) and extension §2. This includes the scalar.
Spend two units of cover to gain $e^{-8E_s}$. Choose $K_0$
so $E_s$ dominates $C(\log P_q+\log M_{q,s})$ above that
level, possible by $M_{q,s}\ge3^{s-q}$ and $\log b_q=O(Z_q)$.
Induction downwards and on the list size gives the stated
exponential bound. On the remaining $K_0$ steps the product
of linear constants costs $P_q^C$ by $\log L=O(Z_q^{1/10})$,
and at most $k-1$ products occur in each expansion tree.
The same root count gives $P_q^C$ in total norm at $q$,
and bounds the multiple scalar sum from $q$ upwards by
$P_q^C$.

Below $q$ use the single hit in total norm. Its linear
cost is $C_{J_{s+1}}L_{s+1}^{-3}\le L_{s+1}^{-2.95}$
without multiplying by the child count. Each product has
at least two factors with $M_{s+1,q}^{-2.9}$ by induction
on size. In units $M_{s,q}^{-2.9}$ each forcing costs at
most $P_q^C M_{s+1,q}^{-2.9}$, absorbing $L_{s+1}^{2.9}$
in $P_q^C$. Summing with the remaining linear decay proves
(1). This uses three as the lowest nonconstant singlet
weight. Both invariant types at three constituents first
occur higher.

## 3. Returning through a fixed physical cell

Write $w_I$ for the sum of the new scalars for $|I|\ge2$
in **field order**, so $c_I=(-1)^{b_I(b_I-1)/2}w_I$ is
their increasing-source-order value for $b_I$ odd labels.
Only $b_I$ even contributes. By (1) these sums are bounded
by $P_q^C$. At fixed $q$ take subsequences for them on
dense tests, extending by (1) on separated boxes. For the
short-distance result below the bound is uniform, so for
an individual evaluation even a further choice of these
numbers causes no change to the already defined expectation.
We claim, for the cutoff limits and four-space limit,
\[
 \left|\omega\left(\prod_i O^{[q]}(V_i;f_i^{(q)})\right)
        -\sum_{\pi:\,\min|I|\ge2}\epsilon_\pi\prod_{I\in\pi}w_I\right|
                          \le P_q^C M_{0,q}^{-14/5}.               \tag{2}
\]
Here $\epsilon_\pi$ brings the odd labels in the blocks into
global order. Multiplying the block conversion signs gives
the global one because cross products of even counts are
even. Thus it suffices to bound each nonempty coefficient
after multiplying by $\exp(-\sum c_I\eta_I)$. Use first
the placement before the scalar translation correction.

Choose a tiling as in jetlimits §§2–3, with fixed physical
side and offset putting $z_q$ at least $\delta_0$ from the
faces. For large $q$ all supports fit inside half that
margin about the center of the list. Reflect the corrected
coefficient to fill every cell. On a set $I$ of labels in
$m$ cells use the submultiplicative weights
\[
  \Omega_s(I)=
  \begin{cases}
   r^{|I|}M_{\max(s,l_0),q}^{14m/5},&s<q,\\
   (r M_{q,s}^{-c_w-1})^{|I|},&s\ge q ,
  \end{cases}\qquad r=P_q^{-B}.
\]
Take $l_0$ fixed large and then $B$ sufficiently large.
The single-cell weighted sum $g_s$ before the root supremum
is at most $rP_q^C M_{\max(s,l_0),q}^{-1/10}$ below $q$
and $rP_q^C M_{q,s}^{-1/2}$ above, by (1) with the extra
cover unit for the count of nearby cells. From $s\ge l_0$
a term touching $m\ge2$ cells has cover
$\ge c_0(m-1)M_{0,s}^{19/20}$ as in jetlimits §2.
With $h_s'$ the corresponding weighted sum, the same tree
estimate gives
\[
 h_s'\le \sup_{m\ge2}\left[
 L_{s+1}^{(14/5+(c_w+1)k)m} e^{-2c_0(m-1)M_{0,s}^{19/20}}\right]
 \left(C_j L_{s+1}h'_{s+1}+p_s(g_{s+1}+h'_{s+1})^2\right)
\]
for $p_s(g_{s+1}+h'_{s+1})\le1/2$, with the local incoming
index here. This uses at most $km$ labels and no count of
unknown partitions after the hit sum. Choose $l_0$
so the first factor times $4(1+C_jL_{s+1})(1+p_s)$ is
$\le e^{-c_0 M_{0,s}^{19/20}}$. This is uniform in $q$
by §1 and $y_s=x+C\log M_{0,s}$. Choose $B$ for the hit
condition by §1 and the two bounds for $g_s$.
Then $h'_s\le r e^{-c_0 M_{0,s}^{19/20}}$ above $l_0$
by induction from zero, and $\le C_{l_0} r$ earlier.

All within-cell scalars cancel by the reflected assignments
and the coefficient exponential. For the others restoring
directly to weight $\Omega_0$ costs at most
$M_{l_0,s+1}^{(14/5+(c_w+1)k)m}$ above $l_0$, absorbed
by the same exponential on increasing $l_0$. Thus their
absolute cost summed over roots and levels is $\le C d^4$.
The unmarked and vacuum bounds of jetlimits §2 give a
filled coefficient with modulus at most
$(C r^{-k} M_{l_0,q}^{-14/5})^{\#\mathrm{cells}}$,
since every cell occurs in the partition at least once.
The reflection step of jetlimits §3 now gives (2) after
expanding the finite scalar exponential.

For one label this bound is uniform on every translate.
The singleton correction of jetlimits (5) is the translation
average of that one-point function minus itself and has
the same bound with factor two. All higher corrections vanish
on the separated profiles. Apply (2) to every sublist in
the correction exponential and increase the power of $P_q$.
This proves the corrected statement, including the possible
singleton shifts of even fields. The cell used in the
reflection estimate has fixed physical size throughout.
