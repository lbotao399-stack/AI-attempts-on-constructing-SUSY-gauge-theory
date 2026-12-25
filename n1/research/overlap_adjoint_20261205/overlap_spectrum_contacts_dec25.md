# Joint elementary contacts in the retained variation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [hybrid (3)](overlap_spectrum_hybrid_dec25.md)
through **2d6b594223611b63b12544fd186374b134e0d32e**,
[moments (1)–(3)](overlap_spectrum_moments_dec25.md),
blob **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**,
[the three grid paths](overlap_division_graphs_dec25.md),
blob **aa92b448538733531227348424686c86db543746**,
and [joint (1)–(7)](overlap_division_joint_dec24.md),
blob **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
Keep the actual massless fitted parameters and the
onsets of moments §1. Put $d\gamma=d|\rho_t|/K_t'$,
a positive measure of mass at most one. It is
invariant under simultaneous rotations of the
full history. Throughout, $y=x_N$.

## 1. Prescription and matrix estimate

Take together the following elementary equation
and ordinary tags, with the actual $a^{-1/2}$ and
$a^{1/2}$ on their respective fine rows, the
joint equation correction and the actual common
births of joint (2).

* All nested tree tags of graphs §1, including
  variable widths and sums with the two budgets
  of joint (1). Nonconstant within-cell data
  use the fine paths and no noise.
* The two other prescriptions of graphs §1
  at fixed positive physical widths, with
  $P=\lceil\beta_{\rm bare}^{14}\rceil$.
* The physical rays with fixed anchors and
  rounded steps of [the ray test §2](overlap_radial_target_dec23.md).
  Use a common compact lift with the required
  margins for this and the fixed path geometry.
* The sixteen local columns of moments §2,
  with the same bounded spin profiles and fine
  weight $a^2$ as for rays. The last three
  families have no blocking noise.

Write $v_i$ for the columns before the extra
fine factors. Use $M_{ij}=v_i^T C^{-1}v_j$ for
the mixed entry in equation-first source order.
Keep the actual elementary birth matrix $N$
of joint (2), written with its source indices
when needed to distinguish it from the cutoff.
The following prescription for $\widehat M$
uses the **discrete** sum with the original
profile weights. All lifts and spin transitions
are as in [the common grid §1](overlap_thermal_rows_frames_dec23.md).
The transport is from the second frame to the first.

| Tags of a pair | Color contraction in the sum |
|---|---|
| Two nested trees | Actual path between corners after canceling the common descent |
| Four runs against four | Straight along axis 1 if the corners agree in 2,3,4, zero otherwise |
| Six runs against six | Straight along axis 2 if the corners agree in 3,1,4, zero otherwise |
| Two rays | Identity at equal anchors, zero otherwise |
| Two local columns | Their entry $G_{ij}$ of moments §2 |
| All other choices | Zero |

Extend by linearity, including the sums over
tree widths. The tree entry is exactly the old
entry. Write $Z_{\rm c}$ for the mixed and
birth exponential in joint (2), and $\widehat Z$
for the one with $\widehat M$ in place of $M$.
We claim
$$
             \|M_{ij}-\widehat M_{ij}\|_{L^2(\gamma)}
                               \le C y^{-1/60}.                    \tag{1}
$$
All fixed support, anchor and path counts may
enter $C$. At a fixed width the tree part may
use its entire counting ball. No sum of the
absolute weights of all roots is assumed.

For two grid tags this follows from graphs (2),
with tree cancellation exact. For two local
columns use **the variance** (1) and mean (2)
of moments, with the numerical weights already
inside the sum. This gives (1), with the discrete
weights kept as stated. To estimate a single
adjoint occurrence on a straight interval of at
least $h_*=\lceil y(\log y)^{3/2}\rceil$ bonds
unused in all other factors, we use
[Fourier (3) and §4](overlap_division_fourier_dec25.md)
on the complete-line row. For the measure
$\gamma$ the result is bounded by $C_A y^{-A}$
for any fixed $A$ times the product of the other
uniform bounds. Indeed under Haar the occurrence
has mean zero. We will take $A=30$ after any
fixed history norm costs. In particular we can
take the absolute bounds on the local factors
to be $C\sqrt y$ here.

## 2. All the mixed entries

For two rays at the same anchor there is exact
cancellation. At unequal anchors expand the
squared norm on two site positions. Let
$M_0=\lceil a^{-1/4}\rceil$ and $\eta=1/M_0$.
By the **geometry** in [the ray comparison (2)](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md),
blob **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**,
outside first-site volume $C\eta^3$ for each
second position, there is a straight single
occurrence of length at least $c\eta^2/a$.
This exceeds $h_*$. The two bounded site
volumes give a squared norm at most
$C(\eta^3+y^{-30})$. The argument uses
the original overlap measure via §1.

For a local column against any one path type
consider first a single root and two endpoints
in the squared average. For tree cells take
$ah\ge y^{-5}$ for now. Use uniform site
weights within the cell before restoring its
prefactor. For the other grids use each cell
separately, and for rays a fixed physical box
as in hybrid §2. In all cases the endpoint
weights after this convention are bounded,
apart from the $C\sqrt y$ on the local
columns. Put $D_*=\lceil a^{-1/2}\rceil$
in this paragraph. Endpoints at maximum
distance at most $100D_*$ cost a fraction
at most $C(D_*/h)^4$, using the side of
the chosen box for rays. For the others
use [paths §1](overlap_spectrum_paths_dec25.md)
on the longer path. The stretch between
$D_*$ and $2D_*$ steps back misses the other
path and both fixed-radius local stencils.
This uses only the triangle inequality and
monotonicity, valid also with this larger
$D_*$ on the common lifts. A path has
at most $C(M_0+N+1+\log(1+d))$ straight
runs. Thus the stretch contains an interval
of length at least
$$
       \frac{D_*}{C(M_0+N+1+\log(1+d))}>h_* .
$$
The cost of the squared average is at most
$C y[(D_*/h)^4+y^{-30}]$. This estimate also
works for a common anchor at the boundary of
a lift by using the original signed paths.

For a ray against one grid type, at fixed
second site, use the affine time coordinate
test of [massless contacts §2](overlap_massless_contacts_dec23.md),
blob **e4ec80a29720579bc15ec8e1d0825f5acca1f28f**.
For clarity let the first site range over a
cell of physical side $u\ge y^{-5}$. Excluding
the strips of width $\eta$ in axis 1 and time
at the ray anchor costs fraction $C(\eta+a)/u$.
In the middle third of the steps the ray then
has at least $M_0/4$ first-axis runs of length
at least $\eta^2/a-2$ with pairwise different
rounded time coordinates. A parallel run on
the grid path to the same site can disqualify
at most one by equality of time coordinates.
There are at most $C(1+N+\log(1+d))$ such
grid runs. For any candidate and a fixed run
in either path to the second site the same
equality restricts the time of the first site
to an interval of length $C a$, since the
coefficient of that time in the affine
coordinate is at least $1/4$. For all these
tests together the excluded fraction is at most
$$
          C a M_0(M_0+1+N+\log(1+d))/u .
$$
The count is on a compact ray lift with the
fixed seam signs, allowing the boundedly many
relevant translates of each interval.
Thus the squared average costs the sum of
these two fractions and $C y^{-30}$. Sites
outside the support have zero weight in the
average. The tests can be imposed only on
the active sites.

For the fixed extras the number of cells is
bounded. For a tree at one width $h$ the sum
of the absolute prefactors is bounded by
$C_B$ on the relevant cells at bounded
physical width, by Cauchy–Schwarz on
$|w_{h,X}|(ah)^2$ as in graphs §2. If the
width is larger than the fixed box use
$C(1+d)^2$ instead. This latter cost and
the $C(1+\log y)$ possible widths with
$ah\ge y^{-5}$ are harmless by the onsets
of moments. For $ah<y^{-5}$ each tree term
is bounded by $C\sqrt y |w_{h,X}|(ah)^2$
against a ray or local column. Average
the gauge rotations at all tree roots,
except the fixed ray anchor if present.
Each term at a rotating root is centered
in its own rotation only. Use the squared
weight bound on these terms and bound the
excluded term directly. The resulting
$L^2(\gamma)$ cost summed over these
widths is at most $C\sqrt y\,y^{-10}$ by
the geometric sum. This proves (1).

## 3. Restoring all degrees and contacts

Use total radii at most $R$ in each elementary
kind. Use the integral in the variation of
the **vector** with coefficient weights,
before a gauge projection, and the joint
polynomial $\mathcal Y_t$ of combined (4).
For the expanded elementary family it uses
the identical prescription. With the fixed
history multiplier $e^{C' V_t}$ allowed
in [birth (2)](overlap_division_birth_dec25.md)
we obtain
$$
 \boxed{\displaystyle
   \frac{e^{C' V_t}}{\mathcal Z}\int
         \|\mathcal Y_t-\widehat Z v_t^{\rm hist}\|_r\,d\mu
                                \le C_R y^{-1/100}.}               \tag{2}
$$
All the equation and fine-contact removals
involving the retained centered rows are
made with their actual columns at those links.

First use hybrid (3) for the nonempty centered
words. As in combined §3 after undoing the
output unitary transformation the dependence
on the gauge rotations is a polynomial of
degree at most the number of path rows in
adjoint entries. The local rows introduce
no such entry. Thus joint (5) still holds
in the Hilbert norm. For coefficients on
$l$ tags from the contact exponentials,
use the direct-sum skew form of joint §3
with the additional local columns. At a
fixed background take the $L^2$ or $L^4$
norm in the rotations. The old bounds
per column are $C\sqrt{1+l}$ by Hölder
and joint (4). For the local ones use
$C\sqrt y$. Hence the corresponding bound
on the Pfaffian is
$$
              [C(\sqrt y+\sqrt{1+l})]^l .
$$
A difference from omitting the fine contact
gains $a$ times this bound, with the $l^2$
choices absorbed by increasing $C$. This holds
also when the local rows meet the path endpoints.
The sum of these bounds with $(2R)^l/l!$
is at most $C_R e^{C_R\sqrt y}$ by
$(b+c)^l\le 2^l(b^l+c^l)$. Cauchy–Schwarz
in rotations, then the integral and the
radius sum as in combined (5), give
$C_R a^{\varepsilon/2}$ for the difference
from $Z_{\rm c}v_t^{\rm hist}$. Indeed
$e^{C_R\sqrt y}a^{\varepsilon/2}\to0$ and
the empty-word fine contact uses the bound
$e^{C' V_t}K_t'a$ before the same factor.
No increasing power of $y$ per marked
degree has been discarded.

Next restrict to the invariant event where
each of the sixteen sums $a^4\sum_{v\in B}|h_{i,v}|^2$
on the fixed box is bounded by a sufficiently
large fixed constant. The complement has
$|\rho_t|$ mass at most $C a^{5/2}$ by
moments (1)–(2). On it the preceding orbit
estimate on $Z_{\rm c}$ and the same or
better one on $\widehat Z$ give total error
at most $C_R K_t' a^{5/2}e^{C_R\sqrt y}$
before the multiplier. On the event itself
all local counting norms are bounded.
Both exponentials have the same tree
and birth part. Split off that part as
in graphs §3. Its absolute coefficient
norm has $L^4(\gamma)$ bound $C_R$ by
joint (6). In the additional exponent
each pair uses at most one tree row.
At fixed links on this event the $L^q$
rotation bound per mixed coefficient of
either additional exponent is at most
$C\sqrt q$, $q\ge2$, since only that
tree row may have growing counting norm.
Thus the exponential of the sum of the two
additional absolute exponent norms has
$L^4$ bound $C_R$ on the event, using
$(C_R\sqrt l)^l/l!$ at order $l$.
Apply (1) and Hölder with exponents
$4,4,2$ in the interpolation of the two
additional exponentials. The resulting
cost is $C_R K_t' y^{-1/60}$. This proves
(2) since all these fixed products of
volume factors including the multiplier
are bounded by $y^{1/1000}$.

The sum at twice any fixed radii gives a
tail factor $2^{-b}$ at degrees at least
$b$ on the original radii. The estimate
controls all original coincidences before
the indicated gauge observations, but
retains no spectral labels in degrees
above two.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
