# Measured links, arbitrary singlet insertions and auxiliary slots in one measure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Keep November Proposition 118.6 and Lemma 118.7
on pp. 954–955 with the adjoint substitutions of
Variation. The support, spin signs, physical
references and cutoff law are those of Limits.
We retain the measured graph with its actual
incidences when testing the higher products.

* [Variation (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Passage (7)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Local (3)](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Table (1)–(3)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Contacts (1)–(4)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Widths (1)](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
* [Joint (1)–(4)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Forest §§1–2](overlap_division_forest_dec25.md)
  **9417225582a158e7f1eb2ebd5f8e1df18fb2499b**.
* [Angles §§1–4](overlap_spectrum_angles_dec25.md)
  **adbbd09d7f19999bfd1356b3c84a31726c380523**.
* [Geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Fixed sewing §§1–3](overlap_mixed_sewing_dec25.md)
  **0d6a9488e23f5b1585c1c9d9ba3f6696eb0f895e**.
* [Family §1](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Products §§2, 4–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Derivatives §4](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Limits §§1–2](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (2)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.

## 1. Comparison at two retained levels

Keep the period $d$, spacing $a=a_N$, coupling
$y=x_N$ and normalization $\mathcal Z$ of Variation.
Let $s$ be the largest fixed auxiliary level observed
and keep the whole history $A$ from $s$ through
zero. This includes the links at $s$ and all
choices needed to form the columns $B_{l,s}$ for
$l\le s$. Use $s=0$ and project out these arguments
when none are observed. Choose $t>s$ fixed above
the references of the physical word and its
sublists. Take $N>t$.

Use a fixed ordered list of elementary labels of
Table, gauge averages of Widths (1) and the
physical insertions of Limits §1 including
derivatives. The unit bounds on profiles are
those of the respective estimates, allowing
the additional derivative costs of Derivatives
§4. Include all powers of the cells and fields
as in Family. For the physical insertions first
use Products with start $t$, including **all**
its counterterms. Apply the ordered operator to
Contacts (1) with its indicated choices. Keep
every exterior output at $s$ after the transfer.
Include any fixed positive measured widths,
variable tree widths, common grid products and
the fixed polygon prescriptions of Angles.
Denote the total number of labels by $b$.

Let $h=3^k$ be the first ternary width with
$ah\ge y^{-3}$, so that $ah<3y^{-3}$. For
large cutoff $h>2h_*$ with $h_*$ of Passage §4.
Use $W$ for the full graph of grid products
of width $h$ and polygons, or any projection
including the desired fixed grids by composition.
The measured grid has the original common origin.
With $\Lambda_h$ the microscopic sites divisible
by $h$ on every axis,
$$
          h\mid M_{s,N},\qquad
         \Lambda_{M_{s,N}}\subseteq\Lambda_h .                     \tag{1}
$$
Indeed $a M_{s,N}=a_s>0$ and both integers
are powers of three. The terminal lattice may
start at a finer fixed original level as in
Limits §1. This leaves both the common origin
and (1) intact.

Denote the resulting measure on $(W,A)$ with
values in the output coefficient space by $\nu$,
in the original vacuum units. Write $\nu_{s,t}$
for the measure on $A$ of the marked coefficient
density $\mathcal H_{s,t}$ of Limits (1) extended
by the remaining draws. It uses the physical
insertions alone at start $t$, with their scalar
terms below $s$ included. Define $\nu_{s,N}$
likewise at the microscopic start. For the gauge
averages take $\bar E$ to be the exponential on
the widths below $h$ with their **own unmarked
vacuum means**, and $E$ the unchanged exponential
on the widths at least $h$. Use the discrete
$\widehat Z$ of Table and product probability
Haar $H$ on the microscopic fundamental links.
All products are in source order, with the
permutation back to the prescribed order.
At each fixed coefficient we prove
$$
 \begin{split}
 \big\|\nu-\bar E\,W_*(\widehat Z E\,dH)
                     \otimes\nu_{s,t}\big\|_{\rm TV}
              &\le C_{b,d,s,t}\,y^{-1/60},\\
 \big\|\nu-\bar E\,W_*(\widehat Z E\,dH)
                     \otimes\nu_{s,N}\big\|_{\rm TV}
              &\le C_{b,d,s,t}\,y^{-1/60}
                   +C_{b,d,s} M_{s,t-1}^{-1/20}.
 \end{split}                                                        \tag{2}
$$
Here $W_*$ takes the image on the specified
measured products after multiplying on the same
fine graph. Use the Hilbert norm for vector
variation. Constants include list dimensions,
fixed geometries and the stated test bounds.
Only the second term of the second line is
needed uniformly in $t$. We will also give
(2) in the scalar prescription of Translations.

## 2. Reduction on the original history

By Contacts (4) replace the whole elementary
polynomial by $\widehat Z T$ at cost
$C_{b,d,s,t}y^{-1/60}$. Here $T$ is the
unmarked ket at $t$. This uses Products (12)
at $t$, contraction of the transfer to $s$,
and boundedness of all gauge factors by Widths
(1) at fixed degree. It precedes the choice
of test on either gauge argument.

For an average at width $u<h_*$ in fine units
use Local (3). For $h_*\le u<h$ apply Passage
(7) to each term of its first and absolute
second moments, both against the empty
coordinate of $\rho_t$ and against $|\rho_t|$
using the linear reading of Table §1. Each
term involves only a bounded number of
distinct elementary edges at that width,
of length at least $h_*$. Use the actual
product on every repetition. All errors
after summing are bounded by $C_{t,d}y^{-30}$
since the total absolute weights are bounded.
In product Haar the variance is at most
$C_d(au)^4$. Distinct stencils with no common
edge have zero centered covariance and each
stencil meets only a bounded number of others.
One factor $(au)^4$ thus survives the site
sum. Subtracting the original vacuum mean
$m$ of this average $Y$ gives
$$
      \|Y-m\|_{L^2(|\rho_t|)}
       \le C_{t,d}\big((au)^2+y^{-15}\big)
       \le C'_{t,d}y^{-6}.                                         \tag{3}
$$
Indeed the two first moments, including the
conjugate, and the second moment for $|\rho_t|$
use its own total mass times the Haar integrals.
The vacuum coordinate has mass one. With
Local (3) this covers all smaller widths.
Use Cauchy–Schwarz against Table (3) and
telescope products of bounded averages.
This costs $C_{b,d,s,t}y^{-6}$.

Let $\sigma$ denote the measure on the fine
links and $A$ obtained by applying the physical
operator at $t$ to $\rho_t$ and transferring
to $s$ with the other draws, **before** the
remaining factors $\bar E,\widehat Z,E$.
Its marginal on $A$ is $\nu_{s,t}$ and its
variation is at most $C_{b,d,s,t}$. Its gauge
covariance is the unitary action at the
output sites. Each physical mark is a color
singlet and the conditional laws transform
on the same history. In particular a rotation
off $\Lambda_h$ fixing that grid acts trivially
on $A$ and the output by (1). The operator at
$t$ and all later substitutions read the
retained arguments and choices. They do not
recalculate any fine links selected in Passage
(7). Thus that estimate applies to $\sigma$
in variation, with its constants increased
by the fixed operator bounds.

## 3. The graph including short subdivisions

Subdivide on each affine line at all collinear
polygon endpoints. Identify equal subintervals
with their inversions and omit empty ones, as
in Geometry §1. Use the set $S$ of distinct
rounded endpoints. The fixed separations
ensure eventually at most one such point per
width-$h$ cell. For $v\in S$ keep the fundamental
transport $T_v$ on the actual ternary descent
from its grid corner, or identity there. In
this section write $D$ for the enlarged product
map comprising the full grid, polygon and
these extra products.

First average the lower tree edges in $\widehat Z$
under independent site rotations off
$\Lambda_h\cup S$. Both $W$ and $E$ are fixed.
In particular an interior point of a polygon
does not contribute any rotation to its product.
The surviving straight connectors between fixed
grid corners are also fixed. The lower edges
use the endpoint forest of Forest §1. Each
nonroot has one edge toward its next ancestor
even when the microscopic runs share bonds.
When there is a fixed $v$ off the root, keep
the product along its chain equal to $T_v$.
Off the chain eliminate the rotations in
leaf order. On the chain use the internal
rotations successively, giving independent
Haar on all but the last edge with the last
determined by the product, as in Angles §2.
With no additional fixed point all lower
edges are independent Haar. Restore the
adjoint and seam signs after this calculation.
This averages the **whole** $\widehat Z$ to
$H_{k,S}$ as a function of $D$, keeping
every repeated edge identical. The averaging
is exact against $\sigma$ by §2 and exact
against $H$ as well.

For every fixed $A'>0$,
$$
 \big\|(D,A)_*\sigma-D_*H\otimes\nu_{s,t}\big\|_{\rm TV}
                                  \le C_{b,d,s,t,A'} y^{-A'}.       \tag{4}
$$
The following operations prove (4).

1. For a nonaxial polygon representative choose
   an interior interval separated from all other
   representatives and fixed vertices. Such
   intervals exist after the common subdivision.
   The tick step of Geometry §1 has parameter
   spacing $\eta=1/\lceil a^{-1/4}\rceil$.
   At least $c/\eta$ runs there have length
   at least $\eta/(2a)$ on the parameter axis.
   One transverse slope is nonzero, giving
   distinct rounded values for that coordinate.
   At most $C(1+d/(ah))$ of the values are
   grid coordinates. Thus one such run lies
   off the grid lines. No other product uses
   its bonds, since the $T_v$ stay within
   $C ah$ of the endpoints, and the other
   tick paths and endpoint connectors remain
   within $C\eta$ of their segments. For an
   axial representative off the grid lines
   take its actual straight interior interval.
   In both cases Passage (7) replaces the
   full product by independent Haar. The
   ordered factors to either side preserve
   Haar. The replacement telescopes with
   the other arguments retained.
2. In the marginal after these operations,
   an endpoint off all grid lines enters
   as endpoint only of its own $T_v$.
   Rotate there to obtain independent Haar
   exactly, keeping $A$ fixed. On a grid
   line but off a grid vertex the descent
   moves on just that line. Thus every
   remaining product is a composition of
   grid subintervals after splitting the
   grid edges at these rounded vertices.
   Keep even intervals of one bond, with
   common reversal and subdivision.
3. Replace all intervals of length at least
   $h_*$ by Passage (7). There are at most
   $4(d/(ah))^4+|S|\le C_d(1+y^{12})$ such
   grid intervals. For large cutoff each
   grid edge has at most one interior vertex
   in $S$ and $h>2h_*$. Every remaining
   nonempty short interval therefore has
   an interior endpoint off $\Lambda_h$
   occurring on no other short interval.
   Average the rotation there keeping the
   grid corners and $A$ fixed. This makes
   all the short products jointly independent
   Haar times the marginal on $A$. The exact
   argument applies to the marginal after
   the long products have been separated,
   even if many intervals share a grid corner.

Under $H$ the same steps are exact by the
single-use intervals and endpoint rotations.
Use exponent $A'+14$ in Passage (7) on the
original law. The polynomial count above and
the fixed polygon count give (4), including
after composition and projection. This treats
a line arbitrarily close to a grid line by
its actual lattice incidence.

## 4. Multiplication and the physical density

At fixed elementary degree the absolute
coefficient of $\widehat Z$ is at most
$C_{b,d}(1+y)^b$ pointwise by the counting
norms in Contacts §2. The same bound holds
for $H_{k,S}$ by its rotation construction.
One may use this on the feasible image of
$D$ and set the function to zero elsewhere.
It suffices to apply (4) with $A'=b+4$.
Multiplying by $H_{k,S}$, the bounded $E$
and $\bar E$, projecting and undoing the
exact average under $H$ proves the first
line of (2), using the errors of §2. The
large exponent in (4) is available separately
at every fixed degree.

On the Haar side the **integral** of the
absolute coefficient of $\widehat Z$ is
bounded independently of $N$. Insert all
vertex rotations and use Joint (4) as in
Table §4 on the tree part, or Forest (2).
All other comparison entries are bounded
at these fixed data. This also bounds the
variation after including the gauge factors.
Now apply Limits (1) to replace $\nu_{s,t}$
by $\nu_{s,N}$, with the remaining history
probabilities of mass one. This proves the
second line of (2).

Finally use the physical scalar prescription
of Translations. To distinguish it from the
map of §3, write $D(f)$ here for Translations
(5), with $f$ the physical profiles. Use
exactly its **microscopic** physical polynomial
$Z(f)$, its logarithm $K(f)$ and the average
$P_N$ on the prescribed cell. On the left of
(2) and on both physical marginals multiply
in the same source order by
$$
            e^{D(f)},\qquad D(f)=P_N K(f)-K(f).
$$
This acts also when the joint observation has
zero constant coefficient. No logarithm of
that observation is needed. The bounds of
Translations §3 apply at every fixed degree,
uniformly in $N,t$ at fixed period on the
indicated enlarged profile boxes. Apply (2)
on each complementary sublist in the finite
product. This proves both lines with these
corrected measures, with the same powers.
The full physical marginal at start $N$
then uses exactly Translations (6). This
step never bounds an uncompensated microscopic
scalar or an operator of size $\exp(CV_N)$.

Equation (2) compares measures on which a
bounded Borel coefficient can couple the
measured and auxiliary arguments after all
these operations. At fixed $s,d$ its second
line permits a slowly increasing $t$ provided
the first term is made small at each stage.
It does not yet select that sequence or take
a physical volume limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
