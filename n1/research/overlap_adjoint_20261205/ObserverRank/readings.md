# Many separated retained readings at a fixed period

Use the [hypotheses and order of limits](README.md). In this note $d$ is a
fixed selected physical period, $a_l$ the spacing at level $l$,
$V_l=(d/a_l)^4$ the number of sites and $M_{s,l}=a_s/a_l$ for $s\le l$.
The proof is on the original **massless** reference until §4.
All expectation coefficients are in centered source order, normalized
after integration by the one vacuum coefficient. The word is transferred
as one insertion with shared draws, by
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
Proposition 118.6, Lemma 118.7 and [Birth §1](../overlap_division_birth_dec25.md).
No independence of histories on different supports is used.

## 1. A nonzero two-slot reading at the retained start

Take the interior levels of [Window §1](../overlap_current_comparison_window_dec26.md).
With $x_q$ the running reference variable and $L$ the common step ratio
on the window, put
$$
 K=\lceil\sqrt{\log x_q}\rceil,\qquad t=q+2K,\qquad
 M=M_{q,t}=L^{2K},\qquad p_q=\exp(C(1+\log\log x_q)^3).
$$
The entire interval $[q-K,t]$ lies on one plateau. These $q$ are
arbitrarily large. The fixed constants in $p_q$ may increase a finite
number of times. The factors $M$, $p_q$ and $x_q$ all have logarithm
$o(x_q)$, whereas
$\log(a_0/a_q)=3\pi^2(x_q-x_0)/11$. First fix $q$ and $t$, then take
the fine cutoff $N>t$ sufficiently large on the common trajectory.

Use [Matching §2](../overlap_current_comparison_matching_dec26.md), one spatial
plane and one positive chiral spin component of $F_p\cdot X_\alpha$,
with the stated reflection $C\gamma_4$ on the first component.
Here $F_p$ is the original clover and $X$ is the centered slot.
Use the integral-one smooth profile near $e_4/2$ and its reflection,
both in the rescaled unit ball and mutually separated. The point
matrix of the reflected component at separation $r e_4$ is
$12/(\pi^4 r^7)$ in field order. The fixed smeared entry has real part
at least $6/\pi^4$ by continuity. Use $f((x-z)/a_q)$ and its reflected
partner at a common center $z$.

Take the unit reading at $q$ of [Pairs (1)](../overlap_current_comparison_pairs_dec26.md).
Rebuild its two columns at the **raw retained** start $t$ by
[Columns (4)–(10)](../overlap_schedule_columns_dec26.md) and multiply
each by the original free comparison factor $\widehat S_q h_q$ of
Window (1), with $\widehat S_q=t_q\sqrt{\beta_q}$, $t_q$ the link
derivative unit and $h_q$ the slot weight. These are test coefficients
only. On each draw the two insertions are rows of $B_{t,N}$ with
coefficients on the retained data as in Birth §§1–2. Each term is
one good-neighborhood indicator times one clover and one ordinary
slot with its prescribed $1/(h_t t_t)$. The spin components of the
two rows, denoted by $f_z,g_z$ in that order, have chirality $-,+$.
Indeed the slot substitutions preserve chirality. Charge modulo four
separates the two one-slot characters. The weight $7/2$ lift
intertwines them by the same equivariant readings and uniqueness as
[Matching §1](../overlap_current_comparison_matching_dec26.md). The
retained mask is a gauge test independent of charge. There is no
lower odd field or profile derivative at this weight.

The odd singleton scalar is zero. The two-label starting term and
every full-diagonal subtraction vanish on the separated supports by
[Products §4](../overlap_schedule_products_dec26.md) and
[Translations (5)](../overlap_schedule_translations_dec26.md).
Thus this is literally a two-slot reading. For all sufficiently
large interior $q$, then sufficiently large $N$ at fixed $d$,
its massless value $L_0(f_z,g_z)$ satisfies
$$
            \operatorname{Re}[-L_0(f_z,g_z)]\ge 3/\pi^4.           \tag{1}
$$
The minus converts the two odd slots from source to field order
by [Words (3)](../overlap_occupied_words_dec24.md).

To prove (1), denote the extracted joint scalar sums in field order
before the two free factors by $w_N,w_t^{\rm raw},w_t^{\rm reg}$,
according to the start. The regular stencil contracts by $M-P$ in
the graph notation of [Conditions (2)](../overlap_current_comparison_conditions_dec26.md).
The raw one uses the full graph $M$ there. We compare both through
$w_N$. In Pairs (3) the regular start uses only its initial stencil
bound and exact readings. These hold at the raw start by Columns
(5),(8)–(10) and Birth §2. More explicitly, at $t$ take the separate
bounds $p_q M^{-9/20}$ for the two singletons at either start.
At $q\le l<t$ the difference has the extra
$M_{l,t}^{-1/30}$ by Columns (8)–(9). In the joint forcing the
difference of products uses one such difference, and both starting
joint arrays vanish at their respective starts. The separated-support
gain in Pairs (4) is retained at the first step since Birth §2
uses the same support and hit estimates. The linear term and the
root sums of Pairs (4)–(5) then give
$$
 |w_t^{\rm raw}-w_N|+|w_t^{\rm reg}-w_N|\le p_q M^{-1/40}.
$$
For the retained raw pair the **sum over roots** of each nonscalar
array at level zero is at most $p_q M_{0,q}^{-29/10}$ by Pairs (5).
At fixed $d$, the normalized terminal cost is at most $C_d$ times
the sum of the joint bound and the product of the singleton bounds,
by the finite partition estimate of [Limits §2](../overlap_schedule_limits_dec26.md).
Indeed level zero has fixed volume, the unmarked regular exponential
and packing have bounded absolute evaluation there and the scalar
and vacuum estimates of [Reflection §4](../overlap_schedule_reflection_dec26.md)
apply to that unmarked factor. This leaves a terminal error at most
$C_d p_q M_{0,q}^{-29/10}$ after increasing $p_q$.

Apply Window (1) to the **regular** scalar. Including the above
comparison and the factors $\widehat S_q h_q\le p_q$, the error
from the free smeared value is bounded by
$$
 C_d p_q M_{0,q}^{-29/10}+
 p_q\big(M^{-1/40}+L^{-29K/10}+L^{-2K}\big)+p_q^{C K}x_q^{-1/2}.
$$
This tends to zero as $q$ increases since $K\log p_q=o(\log x_q)$
and $\log p_q=o(K)$. The bounds are uniform in the center, with
the prescribed spin lift. This proves (1) directly at the fixed
period. There has been no exchange of volume and resolution limits.

## 2. Summing the connected readings

Pack a fixed cube strictly inside the period by a grid of centers
$z_i$ of mesh $3a_q$, keeping the balls of radius $a_q$ inside it.
For the number $k$ of centers one has $c_d V_q\le k\le C_d V_q$.
Keep the rows $f_i=f_{z_i},g_i=g_{z_i}$ and their partners
$f_i'=\bar f_i J_{\rm spin},g_i'=\bar g_i J_{\rm spin}$, using
$J_{\rm spin}$ of Words §1. They are again retained one-slot
stencils. The clover and the mask are real in the original adjoint
basis and the rows intertwine the paired structure by
[Physical §2](../PositiveHistory/physical.md).

Assign each of these $4k$ occurrences its own odd label.
On these labels use the square-zero generating polynomial of the
raw slots on the left of the incoming ket. Start just with the
linear exponent. In particular **no** multi-label term is inserted
between a probe and its partner. Coinciding letters are tested by
the actual alternating product. This is a finite retained reading,
without a choice of renormalized composite at a coincidence.
Write $L_0(I)$ for its normalized coefficient for an ordered list
$I$ and $C_0(I)$ for the corresponding logarithm coefficient.
For source order apply the sign in Birth §1 to the whole homogeneous
coefficient. Since odd vacuum words vanish, this sign is multiplicative
on contributing even blocks. In particular $C_0(i,j)=L_0(i,j)$.

In the bounds below a fixed product $p_q^C x_q^C M^C$ will be
displayed with possibly increased exponents. All such costs have
logarithm $o(x_q)$. We claim
$$
 \begin{aligned}
 \sum_{\substack{|I|=j\\\mathrm{label\ sets}}}|C_0(I)|
       &\le C_d p_q^C x_q^C M^C V_t,\qquad j=2,4,\\
 \max_{\substack{|I|=2\\\mathrm{label\ sets}}}|C_0(I)|
       &\le C_d p_q^C x_q^C M^C.                                  \tag{2}
 \end{aligned}
$$
A label set uses any one fixed ordering. This claim includes the
overlapping stencils on a single support.

**Input cost.** A site meets at most one center and a bounded
number of its labels. The retained lift in Columns (8) at weight
$7/2$ is bounded by $C M^{-1/2+1/100}$. The norm of the raw right
inverse in (5), the two weights, the normalized link factor
$t_t^{-1}$ and the finitely many derivative and cover costs fit
$p_q^C x_q^C M^C$ by [Integration (3)–(5)](../overlap_schedule_step_dec26.md)
and Pairs §2. On the masked stencil one uses the derivative
bounds of Birth §2. The numerical coefficient bound on a draw
also follows from compactness of the clover and the same weights.
There are at most $C M^4$ sites for a prescribed label. These
estimates include the partner rows without any translation
average in the product.

**Per-root recursion.** For $1\le j\le4$ take $A_s(j)$ to be
the supremum over roots of the sum of all costs with exactly $j$
labels in the regular exponent and exceptional entries, plus
the new step scalar cost on those supports. Use
[Connected (1)–(3)](../overlap_division_connected_dec24.md) at
unit radii, evaluated profiles and cover exponent two. Extracted
numerical terms are counted at birth and never used as inputs.
One may bound the incoming nonscalars by $A_{s+1}(j)$.
At the start $A_t(1)\le p_q^C x_q^C M^C$ and the higher costs are
zero. At $s<t$ put $L=L_{s+1}$. The linear bound of Columns (2)
includes each prescribed child and the scalar. Sum its $L^4$
children. The minimum weights are $7/2$ for odd labels and
three for even nonconstant singlets after scalar extraction.
By the ratio choice in Pairs (4), the resulting factors are at
most $L^{51/100}$ for odd $j$ and $L^{101/100}$ for even $j$.
With $p_s$ the step polynomial of [Products (7)](../overlap_schedule_products_dec26.md),
the remaining terms are bounded by
$$
 \sum_{\substack{2\le h\le j\\\mathrm{marked\ occurrences}}}
 p_s^{h-1}
 \sum_{\substack{j_1+\cdots+j_h=j,\ j_i\ge1\\\mathrm{ordered\ degrees}}}
 \prod_{\substack{1\le i\le h\\\mathrm{occurrences}}} A_{s+1}(j_i).
                                                                    \tag{3}
$$
For clarity, in this application of Products (7) the sum over
label sets is **inside** each root bound. For the linear estimate
perform the reading at each assigned input root before taking
absolute costs. In (3) keep one incident anchor and sum the
other entries at hits as in Connected §3. The conversion costs
$C(1+b_{s+1})^4(1+n)^4$ at cover $n$, paid by the spare exponent
and the step polynomial. In a nonzero term the labels on the
occurrences are disjoint. After the slot assignments and the hard
tests, dropping that restriction gives the product of independent
positive sums in (3). No factor counting centers is left. Only
homogeneous coefficients through degree four are needed. One may
extract them at small radii before removing the radii, using the
multilinear bound. Smallness of the unit-radius sum is unnecessary.
Birth §2 gives the same bound at the raw input, including contacts
of coincident labels with the incoming ket. The powers in the step
polynomials down to zero are bounded by $p_q^C$ by Pairs §2 and
Integration (3)–(4).

For every $1\le j\le4$ this gives
$$
             A_s(j)\le p_q^C x_q^C M^C M_{s,t}^{3j/4}.              \tag{4}
$$
Indeed, induct on $j$. Each forcing in (3) costs at most
$p_q^C x_q^C M^C M_{s+1,t}^{3j/4}$. For $j=1$ the linear factor
is bounded by $L^{3/4}$. For $j\ge2$ use
$L^{101/100}+1\le L^{3j/4}$ at the large ratios, and descend
from the top with a single enlarged constant. Any fixed finite
initial interval of the schedule can be absorbed at fixed cost.
The scalar sum over positions and levels is now bounded by
$$
 p_q^C x_q^C M^C V_t
   \sum_{\substack{0\le s<t\\\mathrm{steps}}} M_{s,t}^{3j/4-4}
 \ \le\ p_q^C x_q^C M^C V_t,
$$
since $V_s=V_t/M_{s,t}^4$ and the exponent is at most $-1$.
At level zero remove the numerical exponent before evaluating.
The terminal coefficient of degree $j$ is bounded by $C_d$ times
the finite sum of products of $A_0(j_i)$ of total degree $j$,
by the same normalized partition bound as in §1. The logarithm
through degree four obeys this bound too, by its finite expansion
at constant coefficient one. Each product costs at most
$C_d p_q^C x_q^C M^C M_{0,t}^{3j/4}$, bounded by the first
right side of (2). Adding back the extracted logarithm proves
the first line of (2).

**One pair.** Fix two labels and now sum over roots. At $t$
the singleton bounds have the additional factor $C M^4$.
Each prescribed input root contributes the linear factor
$C_j L^{-3}\le1/2$ without the $L^4$ children. Thus the sum in
scale of each singleton cost is at most twice its starting cost.
For the joint forcing, the root and hit estimate with the two
individual sums costs at most $p_s$ times their product, exactly
as in the sum norm of Pairs (5). The sum of products is bounded
by the product of sums. Summing the joint recursion with the same
linear factor $1/2$ and taking the fixed terminal evaluation proves
the second line of (2). This proof uses no scale-independent
control of a growing physical test family after the cutoff limit.

## 3. Two particular double sums

At mass zero consider the signed complete reading and the
interlaced reading in source order. From (2) we obtain
$$
 \begin{aligned}
 &\sum_{\substack{i,j\\\mathrm{centers}}}
       |L_0(f_i,f_i',g_j,g_j')|\\
 &\quad+\sum_{\substack{i,j\\\mathrm{centers}}}
 \big|L_0(f_i,g_i,f_j',g_j')-
           L_0(f_i,g_i)L_0(f_j',g_j')\big|
 \le C_d p_q^C x_q^C M^C V_t .                                    \tag{5}
 \end{aligned}
$$
Indeed in the first sum the disconnected term
$L_0(f_i,f_i')L_0(g_j,g_j')$ vanishes. Each of its two factors has
charge excess $2$ or $-2$, forbidden on every admitted field by
[Chirality (1)](../../mass_gap_d01_common_residual_trajectory_20261229/chirality.md)
and its $4\mathbb Z$ index hypothesis. In the second sum the
disconnected term within the two centers was explicitly removed.
In either expansion the remaining two pair products cross the
index groups. Their absolute sum costs at most the maximum pair
bound times the total pair bound in (2), twice. The fourth
logarithm coefficient costs the first bound in (2). Each list of
four labeled occurrences here determines $i,j$ even when $i=j$.
We are summing a subcollection of the ordered coefficients with
bounded multiplicity. Enlarging the powers gives (5).

## 4. Transfer after the finer integration

For $m=a\rho>0$ of [Start (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
write $L_m$ for the same linear reading with the physical factor
$\sqrt{1-m}$ per centered slot. At fixed $q,t,d$ use
[Analytic (5)](../../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
at the frozen terminal-plateau stop $s\ge J$ with $s\ge t$.
For $s>t$ carry that retained vector on the unchanged lower history
to $t$, exactly as in [Selection §§2–3](../../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).
The conditional draws have mass one and the lower exterior
substitutions have bounded norm on this fixed prefix. Slot scaling
commutes with the degree-preserving substitutions. Thus the fixed
$t$ estimate follows with a fixed-plateau cost times $P_N\rho$,
where $P_N$ is polynomial in $1+N$. Absorb the prefix cost before
passing to the next plateau, using the finite coordinate tests of
Selection §3. The coefficients on the retained data are bounded
uniformly in $N$ by §2. They can include the fitted deterministic
matrices of that cutoff. Thus the change of each expectation in
(1),(5) tends to zero. The same holds for the displayed products
of expectations by (2), and for both finite sums at this fixed
$q,t,d$. Only the norm **after integration over the finer history**
is used. We do not transfer the absolute value of a configuration
coefficient from one law to the other.

Consequently for sufficiently large $N$,
$$
 \left|\sum_{\substack{i\\\mathrm{centers}}}L_m(f_i,g_i)\right|
       \ge 2k/\pi^4,\qquad
 \text{left side of (5) with }L_m
       \le C_d p_q^C x_q^C M^C V_t .                                \tag{6}
$$
Increase $C_d$ once. A positive-mass charged singleton need not
vanish. We have transferred the same polynomial, without inserting
a new massive coincidence subtraction. No assertion concerning
the massive renormalization of a coincident physical composite is
required for (6).
