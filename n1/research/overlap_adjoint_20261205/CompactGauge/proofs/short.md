# Separated fields at an interior level

## The reference and the small box

First take the [simultaneous simple columns](joint_columns.md).
At fixed upper weight $\bar w$ and parity use the direct sum
$\mathcal V_{\bar w}$ over all $(w,\gamma)$ with $w+|\gamma|\le\bar w$
of the [reading spaces](marks.md), excluding the unit.
Here $\gamma$ is an external profile index. Include as auxiliary
labels all these coordinates before taking the total derivative
complement. They have the [same construction](collisions.md)
and the [same seminorms](source_limit.md) at this upper weight.
Take one common reference $r$ for the list. An earlier vector at
$r'$ has image $(a_{r'}/a_r)^4\mathcal L_{r,r'}v$, extended by
zeros, by invariance of the lower spaces. In the notation of
[the diagonal inverse](columns.md) at $s\ge r$ its insertion is
$a_r^4\mathcal D_s\mathcal L_{s,r}$ on that image.
Include their limits in the countable selection. This supplies
tests of all derivatives without assigning a second physical
contact to a descendant.

Use any one interacting $x_q$ for the following bounds and
each copy's own $x_{q,i}$ for its couplings. Put
$$
 Z_q=1+\log\log x_q,\quad P_q=\exp(Z_q^3),\quad
 K=\lceil Z_q^5\rceil,\qquad \epsilon_q=\exp(-Z_q^4).
$$
Keep $J_s=j,L_s=L(j)$ and the slot weights constant
on $[q-4K,q+4K]$. Such interior levels can be required
in [the schedule](step.md). Extend each plateau, after its
entry of size $x_{\rm in}$, past $4x_{\rm in}^2$ before the
final ramp and recovery allowance, and take $x_q$ nearest
$x_{\rm in}^2$. This permits also a second such interior
level of size nearest $2x_q$. Require the finite lists of
pre-ratio bounds here through index $j$ below $L(j)^{1/600}$
before taking the fixed-ratio delays. The sizes, numbers and
reciprocal separations of fixed supports may be exhausted by
integer bounds through $j$. Since $x_s=x_q+B_g\log M_{q,s}$
above $q$, differentiation of $\log P_s$ gives
$P_s\le P_q M_{q,s}^{\eta}$ there for each fixed $\eta>0$
at large $q$. Below $q$ use $P_s\le P_q$.

On a coordinate $V$ write $B_q$ for multiplication by
$b_q^{-2|\gamma|}$. The single field $O^{[q]}(V;f)$ at
$s\ge q$ uses
$$
 \mathcal D_s\mathcal L_{s,q}B_q V,\qquad
        v=a_r^{-4}\mathcal L_{q,r}^{-1}B_q V
$$
where $v$ is its fixed-reference vector. Thus the derivative at
$q$ is in units $a_q$. At fixed $q$ these finite matrices and
their inverses are bounded uniformly in the cutoff and side.
Include their limits and $\beta_q$ at both selections. The
identity holds on separated products. It never changes the
diagonal prescription of a field at its original reference.
Take $k$ profiles $f_i^{(q)}(x)=f_i((x-z_q)/a_q)$ with fixed
compact scaled supports of mutual distance at least $2\delta_1>0$,
unit vectors and unit smooth norms through the order of
[the joint test bound](source_limit.md) increased by
$\lceil\bar w\rceil$. Constants are uniform in the center.

## Decay outside the box

Use $A_s(I),W_s(I)$ for the evaluated array and new number on
sublist $I$, with the singleton numbers removed. Use $|\cdot|$
at one anchor with cover exponent two and $|\cdot|_1$ for its
sum over all anchors. Allow any of the fixed spare cover units.
With $c_w=(\bar w-4)_++1/2$ we have on the reference
$$
\begin{aligned}
 |A_s(i)|+M_{q,s}^{-4}|A_s(i)|_1
        &\le P_q^C M_{q,s}^{c_w} &&(s\ge q),\\
 |A_s(I)|+|W_s(I)|&\le P_q^C &&(s\ge q,\ |I|\ge2),\\
 |A_s(I)|+|W_s(I)|&\le e^{-E_s}
       &&(s\ge q+K_0,\ |I|\ge2),\\
 |A_s(I)|_1+|W_s(I)|_1&\le P_q^C M_{s,q}^{-29/10}
       &&(s<q),
 \qquad E_s=c M_{q,s}^{19/20}/b_q,\qquad K_0\le C Z_q .
\end{aligned}                                                     \tag{1}
$$
For one field use the ordered inverse, endpoint bound
$P_s^C(1+\rho_s/a_q)^R$ for derivative order $R$ and
$b_s\le C b_q M_{q,s}^{1/20}$. A contributing root at cover
$n$ is within $C(a_q+n b_s a_s)$ of $z_q$. The additional
count costs $P_q^C M_{q,s}^4$ with a spare cover unit and
arbitrarily small exponent losses absorbed by the $1/2$.
At two or more positions all initial diagonal lifts
vanish. At each step the unweighted rooted bound including
the number is
$$
 C_j L_{s+1}|A_{s+1}(I)|+
 \sum_{\substack{\pi\ \mathrm{partition\ of}\ I\\|\pi|\ge2}}
 p_s^{|\pi|-1}\prod_{B\in\pi}|A_{s+1}(B)|.
$$
A connected term spanning the supports has $n\ge4 E_s$ by
the hull estimate. Spend two cover units for $e^{-8E_s}$.
Choose $K_0$ so $E_s$ dominates $C(\log P_q+\log M_{q,s})$
on the indicated tail. This costs $O(Z_q)$ levels since
$\log b_q=O(Z_q)$ and $M_{q,s}\ge3^{s-q}$. Induct in list
size and down the levels. On the remaining $K_0$ steps all
linear factors together cost $P_q^C$ by the delayed bound
on $\log L$. There are at most $k-1$ joins in each tree.
The root count then gives total cost $P_q^C$ at $q$ and
for the multiple scalar sum from there upwards.

Below $q$ use total norms. The linear bound now costs
$C_j L_{s+1}^{-3}\le L_{s+1}^{-2.95}$ **without** a child
multiplicity, since each input anchor has one parent.
The simple-product invariant of smallest positive weight
still has weight three. Every nonlinear term has at least
two factors $M_{s+1,q}^{-2.9}$ by induction on size,
leaving a summable power even after restoring the output
weight and absorbing $L_{s+1}^{2.9}$ in $P_q^C$. This
proves (1) also below the individual reference levels.

## The estimate on each return

Let $w_I$ here be the sum of the new **reference** numbers for
$|I|\ge2$ in field order. Take any contractible frame for the
list and any sector with its spin and component returns. Write
$I_{\rm sector}/\mathcal Z_{\rm ref}$ in the units of
[the tile bound](tiled_jets.md) and let $z_{\rm sector}$ be
its empty value. On four-space, componentwise before the
finite invariant projection,
$$
 \left|\frac{I_{\rm sector}(\prod_i O^{[q]}(V_i;f_i^{(q)}))}
                {\mathcal Z_{\rm ref}}
 -z_{\rm sector}
   \sum_{\substack{\pi\ \mathrm{partition}\\\min |I|\ge2}}
       \epsilon_\pi\prod_{I\in\pi}w_I\right|
 \le P_q^C H_q^{-14/5}.                                            \tag{2}
$$
Here $H_q=M_{0,q}$ and $\epsilon_\pi$ is the sign of restoring
the global odd order from the blocks. Indeed each left-source
number is $c_I=(-1)^{b_I(b_I-1)/2}w_I$ for $b_I$ odd labels.
Only even $b_I$ contribute. The product of the conversion signs
is the global conversion sign, since all cross products are
even. Use [the corrected scalar sign §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_schedule_short_distance_review_supplement_dec26.md).
The $w_I$ can be selected on dense tests with (1), but the
estimate holds also for the undetermined reference numbers
before selection up to errors tending to zero in the ordered
limits.

Here is the proof including the volume dependence. In the
initial scalar convention multiply the source polynomial by
$\exp(-\sum_{|I|\ge2} c_I\eta_I)$, with $\eta_I$ in increasing
order. Bound any nonempty coefficient on one fixed physical
tile containing the scaled list with a fixed margin. Apply
[the repeated cuts](tiled_jets.md) to this numerical combination.
At fixed $q$ the comparison error vanishes first in the cutoff.
For a reflected copy use its transported reference numbers,
which agree by the equivariance of the lifts and reflections
in level-zero link planes. At layer $s$ weight a connected
term with labels $I$ visiting $m$ tiles by
$$
 \Omega_s(I)=
 \begin{cases}
 r_*^{|I|} M_{\max(s,l_0),q}^{14m/5}&s<q,\\
 (r_* M_{q,s}^{-c_w-1})^{|I|}&s\ge q ,
 \end{cases}\qquad r_*=P_q^{-B}.
$$
Take $l_0$ fixed large, $q>l_0$ and $B$ sufficiently large.
At one tile the weighted rooted sum $g_s$ costs
$r_* P_q^C M_{\max(s,l_0),q}^{-1/10}$ below $q$ and
$r_* P_q^C M_{q,s}^{-1/2}$ above by (1) with the spare
cover for nearby tiles. On other sheets keep the
[actual winding difference](sectors.md). At **fixed** $q$
the change in these bounds, including all restored within-tile
numbers per tile, tends to zero as the period grows. More
explicitly the derivative norms and reference coefficients
cost $C_q$ times a fixed power of $H_s x_s$, and summing
over all levels leaves at most
$C'_q\exp(-c' D_0^{2/3})$ after the winding gain. This
absorbs the finite $q$ amplification and the root counts,
uniformly through all choices of intermediate returns.
Thus one may use twice the bounds for all sufficiently
large sides depending on $q$. A within-tile multiple number
cancels against the reference except for this same error.
Crucially, the reference exponential never divides by an
empty value in an individual sector.

For the part $h'_s$ visiting at least two tiles, the weight
is submultiplicative under union at fixed level. At $s\ge l_0$
the tour length costs cover $c_0(m-1)H_s^{19/20}$. At most
$km$ labels occur. Consequently
$$
\begin{aligned}
 h'_s\le&
 \sup_{m\ge2}
 \left[L_{s+1}^{(14/5+(c_w+1)k)m}
      e^{-2c_0(m-1)H_s^{19/20}}\right]\\
 &\hspace{6mm}\cdot
 (C_j L_{s+1}h'_{s+1}
                +2p_s(g_{s+1}+h'_{s+1})^2).
\end{aligned}
$$
Increase $l_0$ so the first factor times
$8(1+C_jL_{s+1})(1+p_s)$ is below $e^{-c_0H_s^{19/20}}$.
The initial $h'$ is zero. The bounds for $g_s$ and
$P_s\le P_q M_{q,s}^\eta$ above $q$ give the hit condition
$p_s(g_{s+1}+h'_{s+1})\le1/2$ with large $B$. It follows
that $h'_s\le r_* e^{-c_0H_s^{19/20}}$ there and
$h'_s\le C_{l_0}r_*$ earlier. Restoring a number directly
to $\Omega_0$ uses at most $M_{l_0,s+1}^{(14/5+(c_w+1)k)m}$
above $l_0$, still paid by the exponential. The entire
weighted scalar and logarithmic vacuum cost is bounded by
$C D_0^4$. Removing the weights from a full repeated
assignment now costs at most
$(r_*^{-k} M_{l_0,q}^{-14/5})^M$ on $M$ tiles because
every tile occurs. Empty assignments have modulus at most
one. The probability $1/M$ in the log bound of the repeated
cuts gives the desired power after restoring the finite
reference exponential. For the one-field
[translation correction](translations.md) use the just
proved one-field bound on all translates in the reference,
paying twice its bound. The higher corrections vanish on
the separated boxes. This proves (2).

For the physical law, the finite topological weights including
the central ones multiply both terms of (2). Use
[the count](count.md) and its positive identity contribution.
The sum of the normalized empty terms is exactly one. Hence
the reference polynomial on the right survives unchanged.
The statement with $z_{\rm sector}$ remains useful with
the entire component tensor open. The order in this argument
is cutoff, then side at fixed $q$, then large interior $q$.
It requires no bound on $D_0$ as a function of the cutoff.
