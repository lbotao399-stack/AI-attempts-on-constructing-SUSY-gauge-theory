# Separate variations of coincident six-run transporters

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **154bbfe5b36468ff5b50bcac7fb98ecbde00cc2f**.

Use the fitted massless SU(2) adjoint Majorana half-overlap, periodic
links, four antiperiodic spin axes, fixed orientation, smooth collar,
angle zero, trivial imposed center, positive exponent, all saturations
and one original signed vacuum division. Keep the increasing schedule,
coupling and vacuum selections. Assume the cited estimates on their
stated domains, including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
In Proposition 118.6 and Lemma 118.7, pp. 954–955, use the substitutions
on the joint word. At no stage split two occurrences into independent
gauge samples.

* [Marked (1)–(2), §5](overlap_marked_action_dec29.md)
  **40c9600e83c27cd5b4ae3c06609997c85d815ed0**.
* [Finite (1)–(3)](full_amputated_susy_contacts_dec07.md)
  **73708757cad3fc2c050edf3ba5194a867465bc37**.
* [Coefficients (1)–(3)](overlap_local_ward_coefficients_dec28.md)
  **5f5045f046215936ef2077bd1f3862057f91c112**.
* [Modulus (1)–(3)](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Schedule §1](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Sites §1](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Variation (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Moving §2](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Passage (1)](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Source §2](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Networks §§1,4](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Table §1](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Endpoint §§1–2](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [CPaths (1)–(4)](overlap_local_ward_curvature_paths_dec28.md)
  **151334623f3acf48507d995828297f12dbb144bb**.
* [CPairs (1)–(3)](overlap_local_ward_curvature_pairs_dec28.md)
  **d822a111342b8fb3abadd5dc4c1e28337bb57624**.
* [Curvature (1), §6](overlap_completed_curvature_dec28.md)
  **7d10592356da699c89551b909406a988027e417d**.
* [WardLimits §5](overlap_local_ward_limits_dec28.md)
  **09e40adbad22748f243e378db158a8379f133ea9**.

## 1. One chosen transporter

Fix the selected period $d$, sufficiently late output level $t$ and
a finite list of cells of fixed positive widths as in CPaths §1.
Use the fine spacing $a=a_N$, running parameter $y=x_N$ and
$\beta=\beta_{\rm bare}=4/g^2$ with bare coupling $g$.
In each cell the path from the corner to the site $v$ has the six
directions $2,3,1,4,1,4$ and lengths
$$
 v_2,\ v_3,\ (v_1-P)_+,\ (v_4-P)_+,\ \min(v_1,P),\ \min(v_4,P),
 \qquad P=\lceil\beta^{14}\rceil ,
$$
in offsets from that corner. Write $R_v$ for the adjoint transport
back to the corner. A summand, before its bounded test, is one of
$$
       a^2 R_v F_p(v)/g,\qquad a^{5/2}R_v\lambda(v).                 \tag{1}
$$
Here $F_p$ is the four-leaf clover on an increasing plane and
$\lambda$ is the original ordinary gluino, with the spin and row
choices of Table, without a noise column. The first kind is called
even and the second ordinary. Keep any fixed number of either kind.
Sum over all their sites with bounded deterministic tests, including
repetitions and any imposed coincidences. Keep all corner indices
and the common graph $W$ of Networks, including the specified polygon
products. Test with bounded joint Borel functions on that graph and
the history $A$ at and below $t$, with the singlet projection of
Networks §1 on the history and the full exterior coefficient there.
The graph is held fixed in making this projection.

Select one position. In the raw variation of Finite (2)–(3)
differentiate just $R_v$ of this position. Use either endpoint
separately, all four directions, retaining the insertion on every
actual bond of this path. Use Coefficients (2), with slot and
connection weights $h_N,t_N$ and current multiplier $Z_N$.
Thus the two endpoint coefficients in the variation with original
relative coefficient are both
$$
             \frac{Z_Ng^2}{2h_Nt_N}.
$$
The velocity is on the left. The transported endpoint has its
original one-link transport. On an inverse use the differentiated
inverse, with its minus sign. For the row on the positive profile
derivative multiply both coefficients by $-q_N$ as in Marked §1,
with $q_N$ the relative link coefficient. The same estimates apply
to either choice, and to the reflected spin test. Allow bounded
deterministic multipliers also at the differentiated bond.

For this single varied transporter, let $\nu$ be the resulting
coefficient measure on the stated readings. For all sufficiently
large $N$,
$$
                    \boxed{\|\nu\|_{\rm inv}\le C_{t,d}y^{-2/5}.}  \tag{2}
$$
The constant may include the finite list, widths and test bounds.
This assertion precedes any cancellation between variations of
different factors. In particular it applies to the two positions
in Curvature §6 individually. Their direct clover and gluino
variations are excluded from (2).

## 2. Splitting one of the paths

Write $z$ for the velocity site, at one of the ends of the chosen
bond. Keep its color and spin entries before summing. By
Modulus (3) the cost of the coefficient of the velocity is at most
$$
                      C a^{-1/2}y^{-1/2}.                          \tag{3}
$$
There are two types of terms in the extraction on the fine letters
and centered retained output, by Contacts (1). One uses centered
letters at the assigned sites. The others pair subsets by the
original fine half form, or make the allowed output multiplications.
The fine pairs are local at equal sites, with bounded matrices in
these units. An output incident column costs at most
$C_{\delta,t}a^{5/2-\delta}$ by Variation (7) for any $\delta>0$.
The same expansion for the velocity uses one extra ordinary
coordinate without the prefactor $a^{5/2}$. This is an identity of
coefficients of the undivided polynomial, also when the cut has a
compulsory top form. Never expand by inverse fermion eigenvalues.

With the site weights and (3) set aside, every term at fixed positions
and fixed bond costs at most $C(1+y)^C$ in absolute integrated norm.
Indeed use Variation (1), $\|F_p/g\|\le C\sqrt y$ and orthogonality of
all transport factors. For the signed comparisons below use Passage
(1) and Source §2. The stretch and separation in bonds are
$D_*=\lceil y^6\rceil$, $\lceil y^4\rceil$, respectively. Exclude
the fixed windows at the centered slots, the first-step windows of
any output columns, the clover leaves and the velocity link. The
output columns use Networks §4, keeping the remaining columns on
their actual later inputs. At fixed positions first remove the
nonaxial representatives in the measured graph by that section.
The marked path is now two straight-interval lists with the one
bond read separately. The number of specified intervals and individual
links stays polynomial in $1+y$. Every comparison here is with Haar
times the exact remaining marginal and costs $C_{t,d,L}a^L$ for
any prescribed $L>0$, after increasing its input power. There are
only polynomially many site and bond assignments in $1/a$.
All restrictions in the next two tests are on positions alone.

**Location of the velocity.** Split the straight lines of the original
walks together at their run ends, including the specified graph
reads, with all occurrences sharing each interval. Include the
individual clover links and the window centers among the exclusions.
In this split omit the extra cut for the velocity itself. If the
chosen bond is farther than $10D_*$ along its interval from either
end, there are stretches of length $D_*$ on both sides. A circle
without a cut can be opened opposite the chosen bond. Apply Passage
on the two sides in succession, staying outside the velocity window.
The same argument works with the original centered slot at $z$.
The column at $z$ in an output multiplication uses only its first
window and later data.

In an orientation along the interval, write its fundamental product
as $L U_e R$ with link $U_e$ at the chosen bond. After replacement
$L,R$ are independent Haar, conditionally on all remaining data.
Every use of the interval sees $L U_e R$ or its inverse, except
for the one occurrence with the tangent. For the left derivative
in color direction $i$ the tangent there is
$$
        L T_i U_e R=(L T_i L^{-1})(L U_e R)
$$
with $T_i$ the generator in Finite. At fixed $U_e$ the change
$(L,R)\mapsto(L,L U_e R)$ preserves product Haar. At fixed total
product the mean of the first factor $L T_i L^{-1}$ is zero,
since the adjoint has no invariant vector. The inverse derivative
and the induced adjoint derivative are linear in the same tangent.
The other endpoint only changes the generator by a conjugation
fixed by $U_e$. This proves the vanishing of the replaced term
even if an arbitrary bounded function reads that total product.
It also covers coincident forward and backward occurrences.
Consequently at fixed terminal sites it suffices to sum over
$C(1+y)^C$ possible bonds. This conclusion uses a single tangent.
It would fail for a quadratic reading of two tangents on that interval.

**Location of every terminal.** Use the two tests of Endpoint §1.
For the marked path itself do not count its own velocity as a
witness. For another path allow also the new cut at $z$ on the
marked path, including its adjacent bond. To see this rule, apply
Endpoint §2 with the other walks split at their common ends,
including that cut if on another walk. Use the outward order.
If the path being tested is short and lacks any witness, rotate
at its root. The two segments and the velocity transform together
as one transporter at the ends, by covariance of the tangent
including its endpoint field. At the terminal the slot cancels
the terminal rotation. Only one free root index remains. Use this
argument on the covariant extraction before separating colors.
For a long unwitnessed path the through intervals on the last
$D_*$ bonds continue at least $D_*$ bonds past the terminal in
their oriented axial coordinates. This follows by monotonicity
exactly as in Endpoint §2, including intervals created by the new
cut on another walk. Replace the through intervals from the
continuations. The last $D_*$ bonds are now free. If the tested
path is differentiated, use a stretch on one side of its velocity
bond in this free portion. There are at least $(D_*-1)/2$ consecutive
bonds on one side if the bond lies in it. Source §2 needs only
$O_L(y^5)$ length. The one adjoint occurrence averaged on this
stretch gives zero. The turn and terminal windows are excluded as
before. Thus the stated tests are necessary up to the same arbitrary
power error. In both tests integration is done before any absolute
bound on the coefficient.

## 3. Summing the locations

Let $b$ count all terminals and $m$ the ordinary ones. The product
of their weights is $a^{2b+m/2}$. For each terminal choose a
witness from §2. Draw an arrow to the supplying path, or end the
arrow at a fixed item of the measured graph. Include the fixed cell
corners among the possible fixed items. A witness at $z$ on the
marked path counts as an arrow to that path. There are no arrows
from a path to itself.

We detail the count because a bond in the middle of a path has
more possible positions than a run end. Remove vertices of indegree
zero successively, leaving directed cycles. Reverse this procedure
when assigning the sites. For each cycle release one arrow and
choose its tail site freely in at most $C_d a^{-4}$ ways. Assign
the remaining sites in that cycle along the reversed arrows.
A usual reversed arrow now costs $C(1+y)^C$ choices, as do
fixed targets. For an arrow using $z$ one may first pay
$C_d a^{-1}$ choices of a bond on the marked path, **once**
for all such arrows, as soon as that path's terminal is assigned.
All its sites are then known. This count does not use the location
estimate on $z$. Use it if there is any vertex outside a cycle or
any cycle longer than two. Indeed for $k$ cycles,
$$
   2b-4k\ge2,\qquad
   a^{2b+m/2} a^{-4k} a^{-1} a^{-1/2}
                   \le a^{1/2+m/2} .                              \tag{4}
$$
The last factor on the left pays (3). This also pays all fixed
powers of $1+y$, since $y$ grows logarithmically in $1/a$.

Suppose all cycles are pairs. In each, the two sites $v,w$ obey
$$
                          |v-w|_\infty\le 12D_*                    \tag{5}
$$
on a common lift. In fact every end of one path is coordinatewise
at most its terminal in its cell, **including** either endpoint of
its differentiated bond. The two inequalities follow in opposite
directions as in CPairs (2). Two cells have sides at most $d/32$,
so the two comparisons use the same lift. Now choose one site
per pair and its offset in (5), ignoring the extra cut in this
count. At fixed sites use the first test of §2, which costs only
$C(1+y)^C$ bonds. The result by (3) is bounded by
$$
                       C(1+y)^C a^{(m-1)/2}.                      \tag{6}
$$
Possible multiple choices of pairings can be assigned in a fixed
order by positions. Their number at fixed list size is bounded.

For $m\ge2$ this proves (2). For $m=0$ the velocity is the only
odd letter. If centered, it has cost
$C_{t,d}y^\varepsilon M_{t,N}^{-p}$ by Variation (1), with
$M_{t,N}=a_t/a$, $\varepsilon=10^{-9}$ and $p=3/2-\varepsilon$.
Here $p$ is the distance exponent, distinct from a plane in (1).
If incident with the output it costs $C_{t,d}a^2$ by Variation (7).
These gains apply to (6), since all clovers and transports are
bounded gauge multipliers at fixed sites. This gives (2) also
in this case.

## 4. The one ordinary letter

There is now precisely one mixed pair in every surviving pairing.
First reduce **each** pair to equal sites, including this mixed one.
Use the following version of CPairs §2. Exclude the $3P$ boundary
strips of both cells and strips where a coordinate of a selected
line agrees with that of a parallel line in the other pairs or
fixed walks. The lines considered here are the last time runs and
the penultimate runs in direction $1$. Each has a transverse
coordinate equal to a coordinate of the first site, possibly shifted
by $P$ and by the specified offset. Include the actual clover
windows and single-link factors of the other pairs in these
comparisons. For the marked path in another pair the line of its
velocity bond is already among its original lines. No line test
requires fixing a new transverse coordinate by the velocity on the
pair being examined. At fixed offsets and all other sites the
excluded volume, with $a^4$ per free site, is at most
$C(1+y)^C a$. Sum over the possible bonds only **after** this
count, using §2. Equation (6) with this extra factor pays all the
exclusions.

On the rest both final runs have length $P>100D_*$. If the spatial
coordinates differ, the last time run of the first path has a
private central stretch. Its line differs from the other final
line and the earlier time lines are displaced by $P$ in direction
$1$. At equal spatial coordinates and different times use the
penultimate run instead. Its time is displaced by $P$ from its
site, differs from the other penultimate time, and is outside the
strips of the earlier corner times. A single marked bond and the
fixed terminal windows leave room in either case. Apply Source §2
to the one adjoint occurrence on a remaining stretch. Its mean
is zero. Thus unequal sites cost only the stated errors. No
projection of the derivative of a pair to the derivative of
its averaged value has been made.

Fix all equal-site pairs and write $w$ for the ordinary site.
There are at most $C_d a^{-4}$ choices per pair, with weight $a^4$.
Keep its $\sqrt a$ from (1) in (3). For an output incidence of
either letter even a sum over the full path of at most $C_d/a$
bonds is paid by the factor $C_{t,d}a^2$ above. A fine contact
between the velocity and the ordinary coordinate requires $z=w$
and costs a bounded matrix. Each endpoint has a bounded number
of such occurrences.

For two remaining centered letters at $z,w$, first use the
unflagged bound on each clover. The startup threshold satisfies
$\tau(y)\le C y^{-1/2} S_N$ with $S_N=\exp((\log\log y)^2)$,
by Schedule and Moving §2. Thus each $F_p/g$ is bounded by
$C S_N$ in norm. For fixed sites, on the given marked path,
Variation (1) gives the factor
$$
    C_{t,d} y^{2\varepsilon}
          \min\{M_{t,N},1+d(z,w)\}^{-2p}
$$
in the integrated norm. Here $d(z,w)$ denotes the periodic
maximum distance in bonds. On any one straight run the sum
of the distance factor is at most
$$
       2\sum_{\substack{j\ge0\\\mathrm{axial\ distances}}}
                      (1+j)^{-2p}
                  + (1+d/a)M_{t,N}^{-2p}
       \le C_{t,d}.                                                \tag{7}
$$
Use the axial coordinate of $w$ for the comparison. The same
bound holds on the other endpoint of the links. This proves
summability on the six runs, including when the marked path
belongs to another pair. The fine contact obeys the same
summed estimate, by Variation (1) with no letters.

On the flagged part impose just one flag at a time at a supplying
clover, using Sites §1. Bound all clovers by $C\sqrt y$ and
use Variation (1) with that single event, discarding even the
distance factors. The gain $e^{-S_N^{3/2}}$ pays every fixed power
of $1+y$, including the polynomial bond count of §2. The flag
test is used only on the surviving assignments, **after** the
passage estimates. Altogether the remaining cost is at most
$$
 C_{t,d}\big(y^{-1/2+2\varepsilon} S_N^{b-1}
          +(1+y)^C e^{-S_N^{3/2}}+(1+y)^C a^{1/2}\big)
       \le C'_{t,d} y^{-2/5}.                                      \tag{8}
$$
Indeed $(b-1)(\log\log y)^2/\log y$ tends to zero. This proves (2).

At fixed $d$ one can apply each estimate to bounded retained
insertions at fixed $t$, and on a finite exhaustion choose the
cutoff onsets after $t$ as in WardLimits §5. The subsequent period
limit of the zero coefficient is zero. This uses the retained
prescription. There is no assertion of a bound uniform in $t$
at $t=N$. With $v=w$ and equal corners, the identity
$(X R_v)^T R_v+R_v^T X R_v=0$ for an even tangent $X$ follows
from orthogonality. It was never used in (2). Equation rows,
shrinking widths, and separate variations of the conditional
draws or of the graph tests are outside this calculation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
