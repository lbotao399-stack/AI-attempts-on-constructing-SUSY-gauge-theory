# Common physical graphs for the measured means, the two other paths and the current

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17, C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [widths (1)–(6)](overlap_division_widths_dec25.md)
through **0fccb5d3621c9fc5f9820b25c72a6ea603a4671f**,
[forest (1)–(5)](overlap_division_forest_dec25.md)
and [the three prescribed paths](overlap_folded_means_dec24.md),
blob **9a9724ceb3d332ff86eafeb3b1bb0f3c03dca5db**.
We use the latter's path and connector prescriptions
at the **zero** mass and fitted coupling of joint §1.
No inverse-based estimate at a positive mass is used.

## 1. The common experiment

Use the nested elementary tags of [joint (1)](overlap_division_joint_dec24.md)
at all their widths, including their joint births.
The trees can use the deterministic data on their
cells of profiles (2), with the actual coisometry
for every noisy tag. Also take the extra equation
and ordinary fine tags at any fixed finite set of
positive physical widths of means §1. Use the
same ternary grids. Each extra tag has one of
the four-run and six-run prescriptions there with
$P=\lceil\beta_{\rm bare}^{14}\rceil$, no added
noise and site column $a^2R_{i,x}^Tf_i(ax)$.
The profiles are bounded by one on a fixed
compact box and zero outside it. The fixed-width
descending option is already included by using
the tree fine tags without noise. All tags have
the actual equation and ordinary scale factors
$a^{-1/2},a^{1/2}$ respectively on these columns.
Keep the subtraction on the full equation list.
Use the centered prescription of combined (4)
with birth (1), and the factor $E_< E_\ge$
of widths. Keep the radii of spectators (3),
absorbing the finite counting norm of the
extra profiles into the elementary budget.
All constants may depend on the fixed widths,
the box and the indicated radii.

Let $W$ be the actual full grid at depth $k$,
with $a3^k$ fixed positive, refining all the
fixed widths and fixed straight observations.
Use common lifts and spin signs. Extend the
observed depth $J$ by empty lists if needed
to include $k$. The number of grid edges is
$4(d/(a3^k))^4$ and at most $C_W y$ by
[Fourier (2)](overlap_division_fourier_dec25.md).
Here $d$ is the physical period and $y=x_N$.
An arbitrary subgraph test is obtained by
projection. In particular subdivision and
reversal use the actual group operations.

Write $H_k$ for forest §1 on the nested tags
alone. For each equation-ordinary pair involving
at least one extra tag retain the following
mixed transport from the ordinary corner to the
equation corner, on the intersection of the
two cells.

| Pair | Transport in the comparison |
|---|---|
| Tree with either extra | Zero |
| Four runs with six runs | Zero |
| Four runs with four runs | Straight in direction 1 if the corners agree in 2,3,4, zero otherwise |
| Six runs with six runs | Straight in direction 2 if the corners agree in 3,1,4, zero otherwise |

For coincident corners the surviving straight
transport is identity. Use the same signed
orientation as for $R_{i,x}R_{j,x}^T$. Write
$M^*_{ij}(W)$ for the discrete pairing in
joint (2) with this replacement, keeping
the profiles, all weights and $C^{-1}$.
Only extra-extra pairs can survive in this
table. Write $Z^*(W)$ for the exponential
of their mixed form $\xi^T M^*(W)\eta$.
For definiteness all exterior variables of
the two kinds of elementary tags are placed
in one common order, equations first. The
product $H_k Z^*$ uses the corresponding
permutation. The current and pair variables
come afterwards.

Let $\nu_W$ be the coefficient measures of the
whole experiment on $W$ divided by the original
vacuum, with the current at $t$ of Fourier (1).
Write $F_N$ for the normalized original
renormalized current and pair experiment
alone of [matching (12)](overlap_division_matching_dec25.md).
In the sum of coefficient variations with the
joint radii we have
$$
 \boxed{\displaystyle
 \left\|\nu_W-\bar E_<\, H_k Z^*(W)\,
                    \mathcal H_W(E_\ge)\, F_N\right\|
     \le C\{a^\varepsilon+ L^{-N/12}
                    + y^{-6}+ L^{-(t-1)/40}\}.}                    \tag{1}
$$
The Haar coefficient measures are exactly
widths §4, including the observations at
variable depths. The other functions of $W$
in this formula multiply those measures
before projection. In particular their
common edges must not be independently
averaged.

## 2. Mixed entries in the positive variation measure

Use the positive measure $d\gamma=d|\rho_t|/K_t'$
of mass at most one. By Fourier §4 it is also
the linear evaluation by the complete-line
row divided by $K_t'$. The constant in $K_t'$
can be increased once to absorb the norm of
this row in the applications of Fourier (3),
or one may take its power $y^{1/100}$ from
Fourier (2). In particular an adjoint interval
of length at least $h_*$ occurring just once,
with all remaining multipliers bounded by one
and independent of the interval, has integral
bounded by $C y^{-20}$ in this measure.
Use Fourier (3) with $A=22$ and zero Haar
mean of the adjoint. This also works for an
interval inside a longer ordered transport,
by retaining both sides of the product.

For a pair involving an extra tag let $\Delta M$
be its actual mixed entry minus the indicated
comparison. We show
$$
                 \|\Delta M\|_{L^2(\gamma)}
                       \le C(1+\log y)y^{-7}.                     \tag{2}
$$
First consider two cells of widths $h,h'$ in
lattice units with nonempty intersection, and
put $u=\min(h,h')$. The intersection is the
smaller cell. Suppose $au\ge y^{-5}$. Use the
average over its $u^4$ sites with **unit-bounded**
profiles, before restoring either column
weight. For two extras the following argument
uses [frames §3](overlap_thermal_rows_frames_dec23.md),
blob **80bd540f3ca0778c4443105c2982e1c28be27f10**.
We give the uniform count also for a variable
tree width.

Discard the $3P$ layers along the faces
of the intersection, costing $C P/u$ in
relative counting volume. For two equal
extra prescriptions all final runs common
to both paths cancel. In the six-run case
remove the last two runs first. This leaves
axis order $2,3,1,4$ to the site with its first
and fourth coordinates reduced by $P$. For
four runs use $1,2,3,4$ to the site itself.
The last differing corner coordinate gives
a single connector in its direction.
If it is the first axis of that order the
table is exact. If later, the length is
at least $u$ by grid alignment and the line
has a transverse coordinate equal to one
of the site coordinates, possibly reduced
by $P$. Earlier surviving segments do not
use that direction. If there is no differing
coordinate the transports cancel in full.
For four against six runs use the penultimate
six-run interval in direction 1 of length $P$
at the fourth site coordinate minus $P$.
All other runs in direction 1 are at the
respective corner times.

For a tree against either extra take
$B_0=3^{\lfloor\log_3(P/10)\rfloor}$.
Discard sites with first spatial displacement
from the tree corner divisible by $B_0$.
Their fraction is at most $1/B_0+1/u$.
The tree then has a positive first-axis
digit at a place less than $B_0$. On the
final spatial line the remaining time steps
are at most $B_0-1$, summing all such places.
The extra's final time run contains the
interval from the fourth coordinate minus
$P$ through that coordinate minus
$\lceil P/2\rceil$. The tree cannot use it.
All the specified single-use intervals have
length at least $h_*$ eventually and each
has a transverse coordinate varying with
the site. The argument is made in a common
lift of the cells. A change of spin frame
only supplies the prescribed signs.

Expand the squared average on two independent
sites in the intersection. The second pair
of paths, or the comparison connectors, has
at most $C(1+N+\log(1+d))$ straight runs.
Coincidence on the moving line of the first
pair requires one specified transverse
coordinate of the first site modulo the
period. The fraction of such pairs is at
most $C(1+N+\log(1+d))/u$. Include both
discarded layers in this count of errors.
On the remaining pairs use the single-use
bound above. Equalities in the table have
zero error on the kept sites. Thus the
squared $L^2(\gamma)$ cost for the difference
of these **averages**, with all spin-color
contractions, is at most
$$
          C\left(\frac{P+1+N+\log(1+d)}{u}
                         +\frac1P+y^{-20}\right)\le C' y^{-14}.    \tag{3}
$$
Indeed $u\ge y^{-5}/a$, $\beta_{\rm bare}$
is between fixed positive multiples of $y$,
and the period satisfies Fourier (2).
This estimate is taken before any additional
bounded graph multiplier is introduced.

For the two fixed extras boundedly many
intersecting cells suffice and the factor
per average is $(au)^4$. For one tree cell
of width $h$ at root $X$ and one extra
cell of width $h'$ restore the factor
$$
                         |w_{h,X}|a^2 h^{-2}u^4 .
$$
At each $h$ these factors sum to at most a
box constant. Indeed sum over the bounded
union of relevant extra cells in microscopic
counting measure. The resulting bound is
the inner product of the nonnegative column
$|w_{h,X}|h^{-2}$ on the disjoint tree cells
with $a^2$ on that union. Their counting
norms are at most one and a fixed constant.
There are at most $C(1+\log y)$ widths with
$ah\ge y^{-5}$ by Fourier (2). This proves
the stated contribution to (2) by the triangle
inequality, without an independence assertion
on different cells.

It remains to handle $ah<y^{-5}$ for a tree.
The comparison vanishes and each tree cell
lies in one extra cell. At a fixed width
each contribution has pointwise bound
$C |w_{h,X}|(ah)^2$. Insert independent
gauge rotations on all tree roots except
the bounded set of relevant extra corners,
using invariance of $\gamma$. After cancellation
of rotations at the fine ends, each summand
at a remaining root is centered in just its
own rotation, since its other endpoint is
one of the excluded corners. Thus the
squared norm after rotation integration
costs at most
$C(ah)^4\sum_X |w_{h,X}|^2\le C(ah)^4$,
where the sum is on these roots. The
excluded summands together have absolute
bound $C(ah)^2$. The geometric sum of these
$L^2$ bounds over the small widths costs
at most $C y^{-10}$. This proves (2).

## 3. The series and the physical graph

Separate the full elementary leading exponential
into $Z_{\rm tree}$ on nested tags with all
their noise, and $e^B$ on the mixed pairs
involving an extra tag. The comparison for
the latter is $e^{B^*}=Z^*$. In the absolute
coefficient norm the $L^2(\gamma)$ bound on
$\|B-B^*\|_r$ is at most $C_R(1+\log y)y^{-7}$
by (2). Also
$$
 \left\|\,\|Z_{\rm tree}\|_r\,\right\|_{L^4(\gamma)}
       +\left\|e^{\|B\|_r+\|B^*\|_r}\right\|_{L^4(\gamma)}
                              \le C_R .                            \tag{4}
$$
For the first term insert all gauge rotations
and sum [joint (6)](overlap_division_joint_dec24.md)
at exponent four. For the second, each extra
column has bounded counting norm pointwise.
Its pairing with a tree column thus has
rotation $L^q$ norm at most $C\sqrt q$ by
joint (4), and the extra-extra terms including
the comparison are bounded. Sum with the
pair radii. In the expansion of the second
exponential at order $l\ge1$ use this estimate
at $q=4l$. The cost is at most
$(C_R\sqrt l)^l/l!$, summable independently
of the list and the cutoff. This proves (4).
Hölder's inequality at $4,4,2$ and integration
along the straight interpolation of $B$ give
$$
       \int\|Z_{\rm tree}(e^B-Z^*)\|_r\,d\gamma
                         \le C_R(1+\log y)y^{-7}.                 \tag{5}
$$

Apply [combined (5)](overlap_division_combined_dec25.md)
to all elementary tags and the operator
$\mathcal A_t E_< E_\ge$. Its cost is at
most $C a^\varepsilon$ on the remainder.
This is valid for these monotone paths with
the actual joint contacts. On the leading
part use widths (2) with the elementary
orbit bound, replacing $E_<$ by $\bar E_<$.
Next use (5), multiplying by
$K_t'e^{CV_t}e^{C_B R_g}\le C y^{1/100}$
from Fourier (2). The error is at most
$C y^{-6}$ in variation on the whole history.
It remains to calculate the image on $W$ of
$$
              \bar E_< Z^*(W) Z_{\rm tree}\,
                                  E_\ge\mathcal A_t\,d\rho_t .
$$

For each additional coefficient the image
of $E_\ge\mathcal A_t\,d\rho_t$ on the
microscopic links is invariant by the
joint change of auxiliary coordinates.
The extra $Z^*(W)$ is a function on the
retained grid. By forest (3) the remaining
$Z_{\rm tree}$ in the image becomes $H_k$.
Use widths (6) on the invariant measure
before this multiplication, with $A=12$.
Applying $\mathcal A_t$ and integrating the
auxiliary data gives the comparison
$\mathcal H_W(E_\ge) F_t$. Both the original
image without the elementary tags and the
comparison are invariant under retained
site rotations, coefficient by coefficient.
For the latter this follows from invariance
of the independent Haar field under endpoint
rotations and invariance of every added
gauge reading. Thus their difference is
invariant as well. For this difference the
absolute cost of multiplying by $H_k$ is
at most $A_R$ of forest (2), by the orbit
estimate there on its variation. The cost
of multiplying by $Z^*$ is at most $e^{C_B R^2}$
pointwise. The total error from widths (6)
is therefore at most $C(1+C_W y)^2 y^{-12+1/100}$.
This argument never estimates the maximum
of $H_k$ over all gauge fields.

The same orbit estimate bounds the multiplier
of $F_t$ in the comparison by a constant
independent of the volume. Use matching (12)
once with the onsets of Fourier §1 to change
$F_t$ to $F_N$. This proves (1). All sums
permit finite exhaustion by the absolute
bounds at the specified radii. A tail at
total degree at least $l$ on half radii
gains $2^{-l}$. On a fixed period use the
bound on $F_N$ of scalar (7). On expanding
periods (1) controls the error uniformly
and leaves that leading volume question
unchanged. In particular with no current
or pair insertion $F_N=1$ identically.
There is no replacement of a link inside
the original blocked mean or of a noise
birth by a new independent path draw.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
