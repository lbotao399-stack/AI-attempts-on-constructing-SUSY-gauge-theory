# Separated mass labels in the presence of an energy tilt

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

## 1. The fixed-site estimate

Use the actual bare faces, original one-division bracket and
order of choices of [Setting](setting.md). For a deterministic
set $D_0$ of at most $P_N$ distinct positive faces put
$$
 \begin{gathered}
 y=x_N,\quad S_y=e^{(\log\log y)^2},\qquad
 \tau=y^{-1/2}S_y,\qquad b_N=\lceil(\log y)^2\rceil,\qquad
 z=\beta_{\rm bare}+2\kappa,\\
 r_p=\|1-U_p\|,\qquad E_p=r_p^2/2,\qquad
 Z_{D_0}=\exp\left(\frac{15}{16}z
          \sum_{\substack{p\in D_0\\r_p\ge8\tau}} E_p\right).
 \end{gathered}
$$
The scalar $\kappa$ is the original collar slope. The
tilt uses exactly the chords of
[Startup §§1–4](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md).

Take $n\le M+1$ prescribed microscopic complete-pair labels
$\mathbf e$ of [Packets §2](packets.md), without $\sqrt q$
on the rows. Fix their sites $x_i$, signs and colors. Define
$$
     d_i=\min\big(\{1\}\cup
                \{\max(a,\operatorname{dist}(x_i,x_j)):j\ne i\}\big)
$$
in physical units. This time take **every other mass label**.
The marks of the tilt do not enter these distances. With
$0<\epsilon\le\min(10^{-9},1/(256(M+1)))$ put
$\lambda=3-\epsilon$ and $\alpha=3-2\epsilon$. Then
$$
 \boxed{\quad
       q^n [ Z_{D_0} P(\mathbf e) ]
       \le P_N a^{(4-2\epsilon)n}\prod_i d_i^{-\alpha}.
       \quad}                                                       \tag{1}
$$
The constant is uniform over the prescribed sites and face
sets with a fixed polynomial cardinality bound. The set
may be specified as a function of the prescribed sites.
A dependence on the drawn links would require another
argument.

The small exponent here is chosen before the plateau ratio.
For the additional results from (1), impose the indicated
lower bounds on $L$, slot weight and delay at each fixed
order. In the increasing choice one may take $M=J$ here,
then include the finite lower bounds before choosing $L(J)$
as in [Step §1](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
This covers every fixed degree eventually. The estimate
does not ask for a repeated choice of $L$ on one plateau.
For fixed parameters already chosen the argument works
whenever the displayed bounds below hold.

## 2. Neutral marks

The strong failure reserve was used in
[the original single-mark argument](../mass_gap_d01_local_integer_charge_bare_startup_dec29/D01-original-bare-startup-strong-failed-action-mark-dec29.md).
For the simultaneous tilt we use the idea of
[Regions §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/64110ee22339ae444bc34b7de48da78f66128b60/n1/research/mass_gap_d01_localized_overlap_energy_20261229/regions.md)
from [PR 1592](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1592).
We give the details needed for (1). The extra issue here
is maintaining the decay in **all** the mass separations
while sums over arbitrary subsets of faces are present.

Give each positive face $p\in D_0$ its own commuting
square-zero label $\zeta_p$ with radius one.
On its owning bare group insert
$$
     1+\zeta_p\big(\exp((15/16)zE_p)-1\big)
$$
when $r_p\ge8\tau$. Fix one incident vertex as anchor.
The vertex is then a flag, the links held in the exceptional
estimate, and the mark is gauge invariant of charge zero.
Preserve the pre-merge ownership of the failed rows, all
branch tests, assigned sets and halo decisions in Startup.
Average the original orientations with total coefficient
one per positive face. A strong face occurs once at a
field on reassembling the packing. Use the sum of the
coefficients over all face subsets **on the final answer**.
It returns $Z_{D_0}$. This last linear functional would
in general fail to preserve a product of two polynomials
in the same labels. The intermediate expansions use the
square-zero algebra throughout.

The failure price before summing in Startup §2 and November
pp. 192–193 is $E_p-b_f\tau r_p$ with $0<b_f<1/8$,
at least $3E_p/4$ on a failed face and $31E_p/32$ on
a strong one. Even with the tilt a price $E_p/32$
remains on every failed face. Other failed-selector
prices remain nonnegative. In a group of $m$ flags at
least $m/4$ positive faces fail, leaving at least
$zm\tau^2/256$ in the exponent. This estimate also works
when bounding a prescribed subset on its own admissible
fields. Each vertex meets at most $24$ positive faces,
so even the loss $2^{24m}$ for separate suprema over all
the incident subsets is absorbed. Indeed $z\ge y/2$
eventually and $S_y^2$ beats every fixed power of $1+b_N$.
Thus the original losses in Startup §§3–4 and the subset
loss still leave $\exp(-c S_y^2 m)$ before the packing sum.
The hit estimate for any particular face is at most
$C\exp(-c' S_y^2)$ since its assigned support hits the
anchor. No derivative of a hard test is used.
This avoids a factor exponential in $|D_0|$ attached
to a small group.

## 3. Two kinds of rooted sums

Use the label algebra, both arrays, charge convention and
hit norm of [Local (1)–(2)](../overlap_adjoint_20261205/overlap_division_local_dec24.md)
and the raw bilinears on the left of the two lists in
[Sites §§1–3](../overlap_adjoint_20261205/overlap_division_sites_dec24.md).
Sum the three colors separately at each label to make
gauge singlets. The prescribed term of (1) is dominated
by that sum by nonnegativity at a field. A repetition
beyond the allowed on-site multiplicity vanishes.
Use the actual fixed $J$ norms of Step on the constant
interval. In particular the sending bound is
$C_J L^{-3/2}$ for each open letter. The two-letter
cost $C_{J,A}L^{-3}$, cover reserve at any prescribed
$A>1$ and arbitrarily small remainder in Local (2)
use the same choices as
[Step §4](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md)
and [Interval §2](../overlap_adjoint_20261205/overlap_window_interval_dec28.md).
The first send uses the third raw list of Sites §2.
It changes the fixed send constants before the choice of
letter weight. No derivatives are put on the raw vertices.
Use $C_{J,A} L^{-3}\le L^{-\lambda}/2$, then the
remaining error at most $L^{-\lambda}/2$ with hit
smallness exponent $\epsilon/2$. Enlarge the entrance
delay or take $s$ farther inside the initial stretch of
[Interval §1](../overlap_adjoint_20261205/overlap_window_interval_dec28.md)
before extending it.

Put $r_*=N-s$. Use the largest $0\le l_i\le r_*$
allowed by
$$
     \operatorname{dist}(x_i,x_j)/a\ge K b_N L^{l_i}
                       \quad(j\ne i)
$$
when $l_i>0$, with the choice zero always allowed.
Take $K$ sufficiently large at fixed $L$. Use mass
radii $y^{-\epsilon}L^{\alpha\min(r,l_i)}$ after $r$
steps. Order the mass labels before faces for the roots.
Maintain the following bounds on the weighted rooted sums
of Local (1):
$$
 \begin{array}{ll}
    i\text{ present, arbitrary faces} &
      u_i(r)=C_h y^{-\epsilon}
                    L^{\alpha\min(r,l_i)-\lambda r},\\
    p\text{ present, no mass labels} &
      u_p(r)=C_h e^{-c' S_y^2} L^{-\lambda r}.
 \end{array}                                                        \tag{2}
$$
Here $h$ in $C_h$ denotes the slot weight. For the second
row delete the mass variables in the algebra before
estimating. There is no need for this smaller bound on a
term containing both a face and a mass. The sum of the
two rows over their respective labels controls the whole
hit, even without a spatial decay argument. Indeed $n$
is fixed, $\alpha<\lambda$, $|D_0|\le P_N$ and
$P_N e^{-c'S_y^2}=o(y^{-B})$ for every fixed $B$
on this plateau. This gives the required smallness
uniformly at every step. The initial bounds follow from
§2 and Sites §2, with a decrease of $c'$ if needed.

For the induction, a pure face coefficient keeps its
radii. A support carrying a single mass label with
**any number of face labels** has charge two modulo
four and cannot supply an extracted scalar. It costs
at most $L^{\alpha\mathbf1_{l_i\ge r}}$ in the change
of radii on step $r$. For two or more mass labels,
Sites (6) on just the mass sites gives
$$
  \sum_{\substack{i\text{ in this term}\\ l_i\ge r}}
        L^{l_i-r}\ \le\ C n'/K ,
$$
where $n'$ is the output cover. The parent displacement
is at most $C_J L^r$ on this interval and the cover
radius at most $b_N$. The same traversal of the
connected cover works when one ignores all assigned
centers except the mass centers. Equivalently, each
mass requiring an increase is separated from every
other mass on that cover, and the successive lengths
in the closed traversal pay those required distances.
Consequently the reserve $e^{(A-1)n'}$ covers even
$L^{\alpha\sum_{l_i\ge r}(1+l_i-r)}$ at large $K$.
The change to **all final radii** is therefore paid
on such an extraction. This proves (2) for increments
at their current radii and for new scalars at the
final radii, including in the presence of arbitrary
face subsets. Charging the distance to the nearest
face instead would discard this estimate.

Sum the scalar costs over all steps using
$\lambda-\alpha=\epsilon>0$. Their sum and the
remaining norms at $s$ are bounded at fixed data.
Use the exponential and packing majorants at $s$,
and the absolute unmarked estimate and one original
divisor of [Probe §3](../overlap_adjoint_20261205/overlap_window_probe_dec28.md).
The final bra here is the vacuum bra of norm one.
One could also include the full positive output sum
there at fixed cost. The bound after removing the
mass radii is $C y^{n\epsilon}\prod_i L^{-\alpha l_i}$.
Since $L^{r_*}=a_s/a$ and $a_s$ is fixed, each factor
is at most $C (1+b_N)^\alpha(a/d_i)^\alpha$ as in
Sites (7). Multiply by $q^n$ to obtain (1).
