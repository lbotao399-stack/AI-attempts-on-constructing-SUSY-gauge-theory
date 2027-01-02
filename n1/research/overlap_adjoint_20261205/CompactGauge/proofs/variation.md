# Absolute variation at a retained level

## A complete-pair identity before averaging

Fix an interacting cover in [the sector sum](sectors.md).
Let $d$ count its simple colors per base site, including
all sheets under consideration. Use the centered letters
$X_{\rm op}$, projection $\Pi$, paired ket and basis of
[the signed comparison](frame.md). At fixed links take
chiral rows $f_{j0}=f_j,\ f_{j1}=\bar f_j J$ of chirality
$\sigma_j=\pm1$. For a selection $E$ of individual coordinates
of these rows let $T(E)$ be the coefficient in this order.
Write $P(A)$ for the coefficient with both coordinates of
each $j\in A$ multiplied by their product of $\sigma_j$.
We use the following polynomial identity with one strength
$s_j$ for each line,

$$
 P(A)\ge0,\qquad
 \sum_{\substack{E\\\mathrm{individual\ selections}}}
  |T(E)|^2\prod_{(j,i)\in E}s_j
 =\left(\sum_{\substack{A\\\mathrm{complete\ lines}}}
                  P(A)\prod_{j\in A}s_j\right)^2 .
$$

First complete orthonormal paired rows within each chirality.
On a plus line the two centered creators give
$a_1^\dagger a_2^\dagger$. On a minus line the two removals
on a full pair give $-1$. Thus $P(A)$ is the paired minor
of the occupied isometry $W$ on the rows obtained by toggling
the complete lines of the plus occupancy. It vanishes for
the wrong rank, otherwise is nonnegative by paired singular
values in the paired orientation. A single toggle gives the
corresponding single-coordinate minor in modulus. Give each
coordinate occupied and empty weights $(1,s_j)$ on a plus
line and $(s_j,1)$ on a minus line. Factor out the product
of the empty weights first at positive strengths. With
$D$ the diagonal of occupied-to-empty ratios, Cauchy–Binet
gives the remaining squared-minor sum $\det(W^*DW)$.
Since $J\bar W=WJ_{\rm range}$,

$$
 \det(W^*DW)=\operatorname{Pf}(W^*D J\bar W)^2 .
$$

Expansion of this Pfaffian selects complete lines, each
with its one ratio and paired minor. Restore the weights
and put strengths of unused lines to zero. For arbitrary
paired stacks $F$ extend each separately to orthonormal
rows $(cF,(1-c^2FF^*)^{1/2})$ with $c\|F\|<1$.
The square root commutes with the paired structure. In
both wedges add filled plus and empty minus lines. Every
word using an auxiliary coordinate annihilates that factor,
by anticommuting it to the right. Replace $s_j$ by $s_j/c^2$
to obtain the identity in the original space.

Use the $2d V_s$ paired output lines of the actual centered
column product $B_s$ from $N$ to $s$, including the waves.
They are paired since these real rows commute with spin.
With $T_s$ the coefficient vector on all these outputs and
$\xi$ its complete-line test of the above signs, the identity
at unit strengths gives

$$
 \|T_s\|=\langle\xi,T_s\rangle,\qquad \|\xi\|=2^{d V_s}.
$$

For $d\mu$ take the positive **gauge** weight with all
normalized auxiliary transitions through $s$. Use as
$\mathcal Z_{\rm ref}$ the product of the simply connected
empty integrals with the same number of copies. By linear
evaluation of the norm before integration, the
[unmarked lower bound](vacuum.md) and [winding sum](sectors.md),

$$
 \mathcal Z_{\rm ref}^{-1}\int\|T_s\|\,d\mu
      \le K'_s,\qquad K'_s=\exp(C A_s),\quad
 A_s=(1+\log\log x_s)^{1/10}(1+x_s+C_*)V_s.
$$

The first factor in $A_s$ pays the stationary and repair
constants at order $J_s$ under the delay in [the step](step.md).
The factor containing $C_*$ may be period dependent off
the selected sequence. For additional microscopic rows $I$
on the left let $T_{I,s}$ be the output vector. Set
$P_s(A)=\sum_{D'}P(A\cup D')$ on all output-line subsets
$D'$. The coefficient of each new strength to power one
on both sides gives

$$
 \sum_{\substack{\epsilon\in\{0,1\}^I\\\mathrm{partner\ choices}}}
             \|T_{I_\epsilon,s}\|^2
 =\sum_{\substack{A\subseteq I\\\mathrm{line\ subsets}}}
                  P_s(A)P_s(I\setminus A).
$$

In particular both factors include **all** output lines
independently. For $Y\ge0$ put
$b(A)=\mathcal Z_{\rm ref}^{-1}\int YP_s(A)\,d\mu$.
Taking roots, summing the upper bounds and applying Schwarz
in the positive measure gives

$$
 \mathcal Z_{\rm ref}^{-1}\int Y\|T_{I,s}\|\,d\mu\le
 \sum_{\substack{A\subseteq I\\\mathrm{line\ subsets}}}
       \sqrt{b(A)b(I\setminus A)} .
$$

The identity is valid at every rank, including at vanishing
empty coefficient. It uses no inequality in the wrong
direction between integrated and pointwise norms.

## Marked positions and events

Write $a=a_N$, $y=x_N$, $b=b_N$ and
$\epsilon=10^{-9}$, $\theta=3-2\epsilon$, $\lambda=3-\epsilon$.
For a step count $r$ after the microscopic input put
$D_r=M_{N-r,N}$, $D_0=1$ in this paragraph. Denote by
$v_j^{(r)}$ the actual parent of a label $j$. Take $m$
individual coordinate rows and $q$ specified events, at
most one per site flag and first transition bond respectively.
For a bond the event is a discrepancy from the **actual**
predictor above a specified positive threshold in chord,
and its site is its fine root. We may also use the smaller
thresholds specified below at the incoming order. Let
$\mathcal B$ be their intersection. Give each label a
number $0<\omega_j\le1$ and integer length $0\le l_j\le N-s$,
zero for events. Require for $l_j>0$ separation from all
other labels by at least $K b^2 D_{l_j}$ in periodic
maximum distance, with a fixed sufficiently large $K$.
At every parent $z$ require

$$
 \sum_{\substack{j:v_j^{(r)}=z\\\mathrm{labels}}}
     \omega_j D_{\min(r,l_j)}^\theta D_r^{-\lambda}\le C_*'
 \qquad (0\le r\le N-s).
$$

The enlargement $b^2$ here allows the varying ratio.
Under these conditions

$$
 \mathcal Z_{\rm ref}^{-1}\int_{\mathcal B}\|T_{I,s}\|\,d\mu
 \le K'_s e^{-c'_j S_y^2 q}
  (C y^{2\epsilon})^{q+m/2}
  \prod_{i\in I}\omega_i^{-1/2}D_{l_i}^{-\theta/2}
  \prod_{i\ {\rm event}}\omega_i^{-1}.
$$

Here $j=J_N$. The delayed rate may decrease with $j$,
with its reciprocal included in the finite list at that
index. We give the proof since using a fixed ratio in
the exponent of every step would lose control on this schedule.

For each complete assignment dominate a site pair by
the sum of the corresponding signed chiral pair over
the colors of its simple ideal. Each summand is nonnegative
by the identity, including when the second component was
chosen first. This is a singlet under the connected group.
A product exceeding the available raw pairs at a site
vanishes. Use one square-zero source per selected pair
and per event with initial radius $y^{-2\epsilon}\omega_i$,
and a further $e^{c'_j S_y^2}$ on events. In the bare
packing multiply by $1+z_i$ at each selected flag in its
assigned set. These sets partition the flags. At each bond
use $1+z_i\chi_i$ with a smooth majorant in squared chord
equal to one from the event threshold and zero through
half the threshold in chord. It bounds the event inside
the positive complete-pair integral. Fix all thresholds
at order $j$ before delay and include inverse thresholds
and derivative constants in that delay.

Each bond selector and each nonzero derivative requires
a genuine discrepancy seed. Use the actual coordinates
on that branch, with hard links held. On $k$ such seeds
or flags the count of choices costs at most
$(1+C'_j e^{c'_j S_y^2})^k$ times the placement polynomial.
Use the seed inequality of [the integrated step](step.md)
on the union, decreasing the rate for the bounded incidence
of the fine and coarse tests. In particular a marked
selector cannot be paid for by an unobserved rare event
at a different site. The per-label normalized cost at
the start is at most $C_d(1+h_N^2)y^{-2\epsilon}\omega_i$
after this increase. One can instead bound it by
$C_d y^{-3\epsilon/2}\omega_i$ by delay. This allowance
includes the color sum and a fixed first stencil.

After $r$ steps multiply label $i$'s initial radius by
$D_{\min(r,l_i)}^\theta$. At a distinguished label $i$
bound the sum over **all** entries and anchors containing
it with these radii and one cover exponent by

$$
 C_d y^{-3\epsilon/2}\omega_i
       D_{\min(r,l_i)}^\theta D_r^{-\lambda}.
$$

The hit at a fixed site with half the exponent left is
at most $C C_*' C_d(1+b_{N-r})^4 y^{-3\epsilon/2}$.
Indeed every determining set contains the propagated
position and a hit at distance $u$ requires at least
$u/(2b_{N-r}+1)$ balls. Sum that exponential in dimension
four and use the parent bound. This beats all required
polynomials at the current index, including any fixed
powers of the current ratio, by the delays. For small
initial indices and arbitrary depth use $x_{N-r}\le y$.

Before changing radii the next distinguished transfer,
with extracted number included, costs at most
$L_{N-r}^{-\lambda}$ times the old sum. In the single
occurrence part use [the first column bound](columns.md)
at weight three **without** the number of preimages.
All elementary pair insertions are even. The leading
constant $C_i L_{N-r}^{-3}$ at incoming index $i$
is at most $L_{N-r}^{-\lambda}/2$ by the pre-ratio
choice. The argument there works with these smaller
input exponents by assigning less than $n/8$ to the
projected cover and keeping a fixed positive fraction
for long terms. In the nonlinear sums root both expansions
at this mark. The extra hit just estimated times a scale
polynomial, the unmarked attachments and the seed changes
fit the other half after delay. Use any fixed larger
output reserve $A$ for this estimate.

For a singleton multiply by the prescribed single radius
increase. A charged site pair alone emits no scalar by
[the regional projection](frame.md), since $\pm2$ is
nonzero modulo every $2h^\vee$ here. This uses the change
between two equal rank **residues**, including on a cover
with a nontrivial total character. An event radius is
unchanged. On a multiple term after step $r$, the spare
cover pays all remaining increases from step $r$ inclusive.
Indeed the parent displacement in original units is at
most $C D_r$. A label with $l_i\ge r$ is now separated
from all others by at least $K b^2D_{l_i}/(2D_r)$.
In a closed spanning walk of length at most $C b n$
on a connected cover of $n$ balls, mark each distinct
assigned center at its first visit. Each such separated
label needs a distinct center. Its distance to the next
distinct center is at least $K b^2D_{l_i}/(4D_r)$.
Include the last-to-first distance. Thus

$$
 \theta\sum_{\substack{i:l_i\ge r\\\mathrm{labels}}}
  \log(D_{l_i}/D_{r-1})
 \le C\theta(1+\log L_{N-r+1})\,n/(Kb)\le(A-1)n .
$$

Use $\log u\le u$ for $u\ge1$, $L_{N-r+1}\le
C(1+\log\log y)^{1/10}$ and enlarge $K$. This gives
the induction and also bounds scalar terms at their final
radii. For a distinguished estimate on an entry just
multiply by its own increase and use the reserve for
the others. Sum the scalar cost since
$D_r^{\theta-\lambda}\le3^{-\epsilon r}$. Its exponential
costs at most $C^{m+q}$. At the stop apply the absolute
exponent and packing bounds and evaluate on $\xi$.
Winding differences of unmarked inputs are already in
the strict step ball. The argument for the added labels
uses the actual cover and only local zeros. A short
connection transports each label and its frame, while
a winding connection retains its full cover. Unwinding
the radii and applying the complete-pair inequality gives
the displayed estimate. An event occurs in both factors
and a coordinate in only one of them. This explains the
different exponents.

## Site weights that work at all ratios

For the first family with bounded multiplicity at a
site, take $\omega_i=(1+m)^{-13/50}$. For each parent,
the separated descendants pack disjoint balls of radii
$D_{\min(r,l_i)}/4$ in a box of side $C D_r$. Count
the zero lengths directly. Hence the sum of fourth
powers of these lengths is at most $C D_r^4$.
Hölder gives the parent condition because
$1-\theta/4-13/50<0$ and $\theta<\lambda$.
Take maximal allowable lengths. With $p=\theta/2$
and $d_i$ the lesser of $D_{N-s}$ and one plus
the nearest other distance, the per-coordinate cost
is bounded by

$$
 C(1+m)^{13/100} y^\epsilon
     (1+K b^2\max_{1\le l\le N}L_l)^p d_i^{-p}.
$$

Use the cap for an isolated site. If length cannot
increase, its next dilation violates the separation
test, which gives this inequality also at length zero.
The same choices work on sublists with their original
weights and lengths.

A second family may use weights one in bounded groups
at mutual distances at least $a^{-1/100}$, with total
size at most $a^{-1/1000}$ and $D_{l_i}\le y$.
At $D_r<c a^{-1/100}$ a parent sees at most one group.
Above it their contribution is at most
$C a^{\lambda/100-1/1000}y^\theta$, bounded since
$y=x+B_g\log(a_0/a)$. A fixed number of additional
groups needs only bounded multiplicity for the
zero-length labels. For their positive lengths with
$D_{l_i}\le y^{1/32}$ and separation between groups
at least $\sqrt y$ the high-parent bound is instead
$C y^{\theta/32-\lambda/2}$. All lengths are chosen
on the union.

For later use choose $t$ largest with
$H_t\le(\log y)^{1/100}$. At every fixed period $t\to\infty$
and for any fixed $C'$,

$$
 A_t\le C_{D_0}(1+\log\log y)^2(\log y)^{1/25},
 \qquad e^{C'A_t}\le y^\delta
$$

eventually for each $\delta>0$, now writing $D_0$ for
the physical side. This permits an increasing stop on the
common depth sequence. In particular $K'_t$ is admissible
before any uniform estimate under volume removal.
