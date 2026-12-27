# The discrete contact matrix and its moments on the selected history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the fitted massless adjoint law of Variation
with spin antiperiodic on every axis. The conditional
integration from November §§7–16 and 118 enters
through Variation, Passage and Local. All comparisons
below are on the same measured links as the original
columns.

* [Variation (1), §§4–5](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Passage (6)–(9)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Local (1)–(3)](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Linear reading (2)](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Joint (1)–(4)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Profiles (2)](overlap_division_profiles_dec24.md)
  **4944a3e51a6941f607060b420a0d189d982d270e**.
* [Graphs §§1–2](overlap_division_graphs_dec25.md)
  **aa92b448538733531227348424686c86db543746**.
* [Contacts §§1–3](overlap_spectrum_contacts_dec25.md)
  **6b9c4d70be4cd2e6ff8b459dddc512e49795dd6f**.
* [Moments §§2–3](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Antiperiodic transfer §4](overlap_antiperiodic_transfer_dec25.md)
  **1a67011c9425be742cd5cff4acbcb73e3a67962d**.
* [Paths §1](overlap_spectrum_paths_dec25.md)
  **91293c030551f52a8dd0dda1db1b60f580dabc15**.
* [Geometry §§2, 4](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Rays §2](overlap_massless_contacts_dec23.md)
  **e4ec80a29720579bc15ec8e1d0825f5acca1f28f**.
* [Frames §3](overlap_thermal_rows_frames_dec23.md)
  **80bd540f3ca0778c4443105c2982e1c28be27f10**.
* [Family §1](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Tags §1](overlap_antiperiodic_tags_dec25.md)
  **fdafd97543cebdd16c0a437fedc72612c0d62d51**.

## 1. Matrix in vacuum units

Fix physical period $d$ and retained level $t$.
Use $a=a_N$, $y=x_N$, $n=d/a$, $d\rho_t$ of
Variation and $\beta=\beta_{\rm bare}$ of Passage.
Use all tags of Contacts §1 with the budgets of
Joint (1), the actual paths and weights and the
spin signs on the prescribed lifts. In particular
only the nested constant-cell ordinary rows
with the specified noise have birth columns.
For the remaining local rows use the sixteen
columns of Moments with their rank conventions.
Keep deterministic profiles bounded as in Family
and Tags, before the final contractions depending
on the measured data. Denote by $v_i$ the original
column before $a^{-1/2}$ on an equation and
$a^{1/2}$ on an ordinary row. The charge matrix
is $C$. In the ordered mixed entry
$M_{ij}=v_i^T C^{-1}v_j$ the equation comes first.

Define $\widehat M$ by the **same discrete site sum**
with the following color contractions from the
ordinary to the equation frame, including the original
spin transitions. Use linearity for superposed rows.

| Pair | Contraction |
|---|---|
| Nested against nested | Actual connector between corners after common descent cancels |
| Four runs against four | Straight connector along 1 when the corners agree in 2, 3, 4 |
| Six runs against six | Straight connector along 2 when the corners agree in 3, 1, 4 |
| Rays at the same anchor | Identity |
| Local against local | Joint numerical entry $G_{ij}$ of Moments §2 |
| All remaining cases | Zero |

The two straight prescriptions include identity
when the corners coincide. Keep the entire matrix
$N_{ij}$ of births in Joint (2), distinct from
the cutoff index $N$. All of its connectors are
tree connectors. With the variation of the
unintegrated ket,
$$
 \begin{split}
 \|M_{ij}-\widehat M_{ij}\|_{L^2(|\rho_t|)}
                  &\le C_{t,d}\,y^{-1/60},\\
 \|M_{ij}\|_{L^q(|\rho_t|)}
 +\|\widehat M_{ij}\|_{L^q(|\rho_t|)}
 +\|N_{ij}\|_{L^q(|\rho_t|)}
                  &\le C_{q,t,d}\qquad(1\le q<\infty).
 \end{split}                                                       \tag{1}
$$
Here and below the constants can also depend on
the fixed numbers and data of the extra cells,
anchors, spin profiles and stencils. No assumption
of independence of entries is made.

By Linear reading (2) the measure $|\rho_t|$ is
the complete-line evaluation of $\rho_t$ with
norm cost $2^{3V_t}$, fixed here. Whenever a
straight interval of at least
$h_*=\lceil y(\log y)^{3/2}\rceil$ bonds is used
once by one adjoint with no other reads of its
selected bonds, its contribution against bounded
remaining factors costs $C_{A,t,d}y^{-A}$ times
their envelopes, by Passage (7) and zero adjoint
Haar mean. One can use an interval inside a
longer product by keeping its two ends in their
original matrix order. We use $A=30$ below.

## 2. Grid entries

For a tree pair the common tail cancels exactly
at every site. The digits below the smaller width
are identical inside its cell. For the other grid
pairs use Graphs §2 with the following count. The
maximum number of straight runs of one tree is
$$
              4(1+\log n/\log 3)\le C_d(1+y).
$$
This counts the microscopic ternary places, including
those inside each changing block. The number of
auxiliary steps alone would not give this estimate.

Consider intersecting cells and let $u$ be their
smaller side in fine units. First take $au\ge y^{-5}$.
In the average with unit profiles on the intersection
discard the $3P$ boundary layers with
$P=\lceil\beta^{14}\rceil$. The cost in fraction is
at most $C P/u$. For two four-run paths cancel common
final segments. For two six-run paths cancel their
common two terminal runs first. The four remaining
axes have orders $1,2,3,4$ and $2,3,1,4$ respectively,
with the first and fourth coordinates of the six-run
endpoint reduced by $P$. If the last unequal corner
coordinate in this order is the first, the remaining
line is exactly the one in the table. If it is later,
its length is at least $u$ and the line has a
transverse site coordinate, possibly shifted by
$P$. Earlier runs do not traverse this line. For four
against six use the six-run penultimate line of length
$P$ in axis 1 at the site time minus $P$. The other
first-axis lines lie at corner times.

For a tree against either extra path discard also
the sites whose first displacement is divisible by
$3^{\lfloor\log_3(P/10)\rfloor}$. This costs fraction
at most $C/P+C/u$. The last positive first-axis
digit leaves less than $P/10$ time displacement
on the final spatial line. Thus the part of the
extra time run from $P$ to $\lceil P/2\rceil$
steps back is used once. Every selected interval
has a moving transverse coordinate.

Square the discrepancy of the averages using a
second site. Each parallel run in the second pair
of paths excludes at most one value modulo the
period of that transverse coordinate. Include also
the comparison connectors, with only a bounded
extra count. The squared norm in $|\rho_t|$ is
therefore at most
$$
    C_{t,d}\left(\frac{P+1+y}{u}+\frac1P+y^{-30}\right)
                                             \le C'_{t,d}y^{-14}.  \tag{2}
$$
Here $\beta$ lies between two fixed positive
multiples of $y$, and $u\ge y^{-5}/a$. The
negligible discarded layers need no cancellation.
For two extras restore $(au)^4$ on boundedly many
cells. Against a tree cell of side $h$ restore
$|w_{h,X}|a^2h^{-2}u^4$ at root $X$ of Profiles.
These sum to at most $C_d$ per width by the
counting Cauchy–Schwarz estimate of Graphs §2.
There are at most $C_d(1+\log y)$ widths on
this range. The smaller widths are treated in §3.

## 3. Rays, local columns and small tree cells

Take $M_0=\lceil a^{-1/4}\rceil$ and $\eta=1/M_0$
for the rays of Geometry. Rays with equal anchors
have identical paths at a common site. With unequal
anchors, square the sum and fix its second site.
By Geometry (2), outside first-site fine volume
$C\eta^3$ in physical units there is a straight
piece of length at least $c\eta^2/a>h_*$ used
once. Thus the squared cost with bounded profiles
is at most $C_{t,d}(\eta^3+y^{-30})$.

Against a grid cell of physical width $u\ge y^{-5}$
use the ray time-coordinate argument of Rays §2
and Contacts §2. In the first-site average discard
strips of width $\eta$ at its anchor in axis 1
and time. The lost fraction is at most
$C(\eta+a)/u$. The middle third of the steps
then has at least $M_0/4$ first-axis runs of
length at least $\eta^2/a-2$ with distinct times.
The grid path to that site excludes at most
$C_d(1+y)$ of them. To coincide in time with
one specified parallel run of the two paths
to the second site requires a first-site time
in an interval of length $C a$, since its affine
coefficient is at least $1/4$. With the bounded
number of relevant lifts this excludes fraction
at most $C_d a M_0(M_0+1+y)/u$ in all. Outside
these events use one of the remaining runs.
Both losses are below every inverse power of $y$.

For a local column against a path keep a single
root first and use a uniform average on its
box of side $h$ in fine units, $ah\ge y^{-5}$,
using a fixed physical box for the ray. The
local factor costs $C\sqrt y$. Take
$D_*=\lceil a^{-1/2}\rceil$ here. In the square
the fraction of endpoint pairs within $100D_*$
is at most $C(D_*/h)^4$. For the others, on
the longer path the portion from $D_*$ to
$2D_*$ steps back misses the second path and
both fixed stencils by Paths §1. This is the
triangle inequality on the common monotone
lift. There are at most $C_d(M_0+1+y)$ runs,
so it contains a straight interval longer
than $h_*$. The squared norm of this average
is at most
$$
       C_{t,d} y\big((D_*/h)^4+y^{-30}\big).
$$
Restoring the weights against a tree costs at
most $C_d$ per width by Cauchy–Schwarz on
$|w_{h,X}|(ah)^2$. The number of widths on
this range is the one in §2.

Finally for a tree of physical width $ah<y^{-5}$
against any extra, ray or local column, the term
at a root is bounded by
$C\sqrt y\,|w_{h,X}|(ah)^2$. The measure $|\rho_t|$
is invariant under independent fine rotations
with the induced rotations on all auxiliary
arguments. Rotate all cell roots except the
fixed extra corners or ray anchor if present.
Every term outside that bounded set has a
single adjoint in its own rotation only, after
cancellation at its fine endpoints. Thus in the
squared integral cross terms between distinct
such roots vanish. Use the counting square bound
on their weights and bound the excluded terms by
Cauchy–Schwarz on their finite set. The sum of
the resulting $L^2$ norms over widths is at most
$C_{t,d}\sqrt y\,y^{-10}$ by the geometric series.
These rules treat arbitrary coincidences in
the discrete sums.

## 4. Local means and products

Use the same Gaussian face projection and all
sixteen simultaneous functions of it in Moments §2.
Its mean estimate needs the antiperiodic change of
pressure in Antiperiodic transfer §4. Specifically
$\beta/\log n$ stays in a compact positive interval.
With $\ell_\beta=1+\log\beta$, the log second moment
of the vacuum probability density relative to pure
gauge is at most
$$
     C n^4(\ell_\beta^2/\beta+\ell_\beta^{17}/\beta^2).
$$
Dividing by $n^4\beta^{-1/15}/\ell_\beta^2$ gives
a quantity tending to zero. Thus the exceptional
probability in Moments §2 remains negligible.
All open-box comparisons there are on pure
gauge. Translation of the site mean uses a spin
seam change of determinant one. Consequently
Moments (2) gives the error $C y^{-1/60}$ on
each unmarked site mean. Apply Local (3) with
the actual bounded spin weights to the difference
from that mean, of $L^2(|\rho_t|)$ norm at most
$C_{t,d}a^{5/4}$. The total numerical weight
is bounded. Together with §§2–3 this proves
the first bound of (1).

The same variance estimate with unit weights
on the fixed support controls each of the
sixteen squared column norms
$a^4\sum_{\substack{v\\\mathrm{support\ sites}}}|h_{i,v}|^2$,
where $h_{i,v}$ denotes the corresponding
local color function. The mean is bounded by
Moments (2). By Chebyshev the set on which
one exceeds a large enough constant has
$|\rho_t|$ measure at most $C_{t,d}a^{5/2}$.
Everywhere the norms themselves are at most
$C_d\sqrt y$. This bounds every fixed moment.
For paths use Joint (4) after inserting the
independent root rotations. Its proof uses
only cancellation at fine sites, the overlap
bound $(\min(h,h')/\max(h,h'))^2$ at one
root and the square budget. Rays and the fixed
extras already have bounded counting norm.
The birth entries have the pointwise bound
from the second part of Joint (4). Apply
Cauchy–Schwarz in counting space to the actual
mixed entries, then Hölder in $|\rho_t|$.
For the comparison use these same bounds on
the tree part and the deterministic bounds
on the other entries. This proves (1).

In particular let
$$
 Z_{\rm c}=\exp(\xi^T M\eta+\eta^T N\eta/2),
 \qquad
 \widehat Z=\exp(\xi^T\widehat M\eta+\eta^T N\eta/2)
$$
with the left sources $\xi$ for equations and
$\eta$ for ordinary labels, in the source order
of Joint. For a fixed list $I$ of $b$ labels
write brackets with subscript $I$ for its ordered
coefficient. At every fixed finite $q\ge1$,
$$
 \begin{split}
  \|[Z_{\rm c}]_I\|_{L^q(|\rho_t|)}
       +\|[\widehat Z]_I\|_{L^q(|\rho_t|)}&\le C_{b,q,t,d},\\
  \|[Z_{\rm c}-\widehat Z]_I\|_{L^1(|\rho_t|)}
                       &\le C_{b,t,d} y^{-1/60}.
 \end{split}                                                        \tag{3}
$$
Indeed these coefficients are finite sums of
products of at most $b/2$ pairs. In the difference
take one changed factor in $L^2$ and the product
of all others in $L^2$ by Hölder with (1).
The empty coefficient is one in both exponentials.
This comparison is in variation before any
further observation of the ket.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
