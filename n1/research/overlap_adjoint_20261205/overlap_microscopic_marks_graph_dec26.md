# Gauge measurements with the physical products inserted at the microscopic level

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the finite conditional sampling of §7.1 and the numerator
transfer and read sets of Proposition 118.6 and Lemma 118.7,
pp. 954–955. All conclusions are on the adjoint schedule below,
under its hypotheses.

* [Passage (1)–(7)](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Variation (1), (7)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Stencils §2](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Translations (5)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Derivatives (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Limits (1), (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Joint §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Sewing (1)–(4)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Angles §§1–4](overlap_spectrum_angles_dec25.md)
  **adbbd09d7f19999bfd1356b3c84a31726c380523**.
* [Volume (1)–(3)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Comparison §4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Marked (1)–(7)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.

## 1. The two marginals

Use the massless adjoint SU(2) Majorana overlap theory of Joint,
periodic links, four-axis antiperiodic spin and trivial center background.
Include all original components with their saturated coefficients.
Fix the period $d$ first and let $a=a_N$ tend to zero. Keep the
auxiliary history $A$ from a **fixed** level $s$ through zero, as in
Sewing §1, with all the slots at $s$ available. In particular one
may retain just the empty coordinate. If several lower levels
are used, perform all their substitutions on the same history.

Use a fixed finite word of the local polynomial singlets of Limits.
Its marks are at the original level $N$, with all the nonscalar
and scalar subtractions of Products, the correction of Translations
and the profile prescription of Derivatives. No further hypothesis
of separation among the marks is made. Start with centered
auxiliary coefficients, in the sense that the auxiliary slots
are read from the same centered characteristic polynomial as
the physical stencils. Write $\nu_{s,N}$ for the marked coefficient
measure on $A$ of Sewing §1 in that prescription. This includes
the entire ordered list and the original vacuum division.

Use $y=x_N$ of Passage. Let $h$ be the first ternary width with
$ah\ge y^{-3}$, and use the products $W$ of Sewing §1, including
the entire grid of width $h$ and the fixed polygons. In particular
one may keep only the measured products at any finite set of
fixed positive widths and the prescribed polygon observations.
Use the original lifts, subdivisions, corners, tick paths
and tie rules. Denote the measured and auxiliary image of the
same marked measure by $\nu$ on $(W,A)$. Let $H$ be product
probability Haar measure on the original fundamental bonds.
We prove, for every $P>0$,
$$
     \boxed{\displaystyle
        \|\nu-W_*H\otimes\nu_{s,N}\|_{\rm TV}
                        \le C_{d,s,P}\,a^P .}                      \tag{1}
$$
Constants include the fixed list, bounds for the physical test
norms of Limits, and geometry bounds as in Joint §2. The
product on the right refers to the image of a **single**
Haar array under the actual link products. It is not a rule
giving fresh Haar variables for repeated observations.

This proves equality of the two limiting prescriptions on this
list, including against bounded jointly measurable gauge tests.
The estimate is the comparison with the actual microscopic
physical marginal at the same cutoff. No rate $a^P$ is asserted
for the convergence of that marginal, or for the error from
changing a mark to the retained start.

## 2. Size and dependence before averaging

Consider the coefficient measure **before** keeping $W$, still
on the fine variables and all the history through zero.
Before applying the last fixed levels it is a finite sum of
terms of the form
$$
     F\,d\rho_{I,s},\qquad
      \sum_{\substack{\mathrm{terms}\\\mathrm{of\ the\ coefficient}}}
                         \|F\|_\infty\le C_{d,s}a^{-K} .           \tag{2}
$$
Here $\rho_{I,s}$ is the measure of Passage §1 and $K$ is a
fixed constant. $F$ can be a linear map on the output.
The conditional probability laws below $s$ can be appended
as probability kernels. In (2) the number of original
coordinates in $I$ and the number of microscopic windows
on which $F$ depends **at fixed first output and choices**
are bounded independently of the depth. The windows have
radii less than $\lfloor a^{-1/100}\rfloor$ eventually.

To see this, give each occurrence of a physical label its
formal source. Products (3)–(5) puts each nonscalar block
of the starting exponent at one site on the corresponding
stencil, with ordinary profile derivatives of order bounded
by the fixed list. This uses the final lift at $N$, even
when the coefficient defining it came from a very large
connected support. Its numerical vector is computed before
the marked integral. It depends on the reference fit and
the cutoffs, with no sampling of the integrated gauge field
in that vector. By Products (6) its size at one site is at
most $C M_{0,N}^{w_I-4+\epsilon}$ for the block of weight
$w_I$ there, with $M_{0,N}=a_0/a$. The finite stencil
coefficients at fixed degree and the number of microscopic
slots in it obey Stencils §2. In an absolute coordinate
expansion the worst extra cost from a fixed number of clovers
and finite differences is polynomial in $1/a$ and the inverse
coupling. At $N$ there is no retained indicator. Each path
in the stencil is of bounded length. There are $(d/a)^4$
positions per block.

The subtracted numbers in Products §4 are deterministic.
The estimate before compensation in Products §5 uses at most
$C V_l M_{0,l}^C$ at each lower step $l$, where $V_l$ is its
site count. The sum is at most $C' V_N M_{0,N}^C$ since
$V_l/V_N=M_{l,N}^{-4}$ and adjacent ratios are at least three.
Here one must use the **polynomial** bound in Products (12).
The final exponential upper bound there would lose (1).
Translations (5)–(6) multiplies the physical characteristic
polynomial in source order by the exponential of a numerical
polynomial with bounded coefficients at fixed degree.
There is no change in a window for this operation. A fixed
square-free coefficient of all the exponentials is a sum
over a bounded number of partitions. The preceding estimates
on each term give (2) even for the absolute sum over sites,
components and raw letters. In particular an operator norm
estimate on a sum has not been used to bound the sum of its
coefficient norms.

By Words (2) and the actual order of the stencils, a term
with the selected microscopic slots is just $T_{I,s}$
in Passage with the prescribed exterior signs and phases.
An ordering change from source to field order uses
$(-1)^{b(b-1)/2}$ once for the entire coefficient of $b$
odd labels, as in Products §2. The final slot projections
and transports between fixed levels are contractions up
to fixed units, by Variation (7). They read only $A$.
This proves the stated support in (2).

There is a useful extension of this **estimate** before
knowing any limit. One can restore any of the raw
auxiliary self contacts and the raw mixed pairings of
these slots with those of a physical stencil, keeping
the centering among physical stencils unchanged.
Indeed expand the half form of Words (2) after stacking
the auxiliary rows $B_l$ and the original coordinates,
as in Contacts (1). A pairing deletes its two slots
with the corresponding sign. A mixed pairing supplies
a column of $B_l$ times the charge pairing. An auxiliary
self pairing gives an entry of $B_l C^{-1} B_{l'}^T$,
where $C$ is the charge matrix and $l,l'\le s$.
Expand its one microscopic slot sum. The number of
new pairs is bounded at fixed degree. Even paying
$12(d/a)^4$ per such sum gives (2) with a larger $K$,
by Variation (7). At fixed first output, later links
and tags each factor of a column depends only on the
first-step window about its microscopic end by
Variation §5. Thus this extension has the same fixed
window count with the allowed radii. For arbitrary
slots at $s$ there is a finite upper bound on the
degree at this period and level. The estimate does
not yet identify the raw marginal on $A$.

## 3. The shared graph

For the graph argument one may include the extra products
$T_v$ of Sewing §3 from the grid corner to a rounded polygon
endpoint $v$, with the orientations there. All measured
variables are the actual functions on fine links, with
one value for each occurrence of the same edge. We will
use Passage (1) with the exponent $P+K+2$ in (2).
Fix a stretch available for a measured product, unused by
all remaining products under consideration. If it has
length at least $D_*=\lceil a^{-1/20}\rceil$, apply that
estimate separately to each term of (2). In that term
exclude the positions of $I$, the windows of $F$ and
any fixed endpoint windows. The remaining arguments and
coefficients are functions of the allowed complement.
After projection onto the same measured product and
remaining variables, the Haar replacement therefore
costs
$$
                         C_{d,s,P} a^{P+2}.                         \tag{3}
$$
It removes exactly that measured variable and takes its
Haar product with the original remaining marginal. The
complementary data are used separately and then forgotten.
In particular the preserved marginal is that of the
**sum** of the terms. This permits subsequent use of
gauge symmetry even if an individual summand in (2)
is not invariant.

Here are the details of the geometry, following Sewing §3
with a longer threshold.

1. Split collinear polygon intervals at all their fixed
   vertices, identifying reversals and empty intervals.
   Use a straight interior interval of each nonaxial
   representative away from the other representatives
   and from all endpoints. As in Geometry §1, the tick
   spacing is $\eta=1/\lceil a^{-1/4}\rceil$. At least
   $c/\eta$ of its runs have length at least
   $\eta/(2a)$ on the parameter axis. A nonzero transverse
   slope gives distinct rounded coordinates, of which at
   most $C(1+d/(ah))$ can be grid coordinates. Since
   $1/(ah)\le y^3$, one such run is off the grid lines.
   The tick and endpoint corrections stay within $C\eta$
   of the prescribed representatives and the $T_v$ stay
   within $Cah$ of endpoints. Thus this run can be used
   in (3), since $\eta/(2a)>D_*$ eventually. An axial
   representative off the grid lines has its own
   straight interior stretch. Use (3) for these products
   too, keeping the remaining arguments at each step.
2. After those variables have been replaced, each
   endpoint $v$ off the grid lines can occur as endpoint
   only in its own $T_v$. An internal visit to $v$
   contributes no gauge rotation to a complete product.
   A rotation there therefore removes $T_v$ exactly.
   In fact the original marked measure is covariant
   with the output action at level $s$, and the
   coefficients of the stencils are singlets after
   the sums in (2). The same holds after restoring
   the indicated auxiliary contacts by covariance of
   the charge form and the columns. By Sewing (1) every
   site at level $s$ and below is a grid vertex for
   large cutoffs. Thus a fine site rotation off that
   grid fixes $A$ and the output. This argument uses
   the original marginal on the remaining variables,
   tensored with Haar for the removed ones.
3. On a grid line the descent to a point off the grid
   vertices uses just that line. Split each grid edge
   at the actual interior vertices of the polygon list.
   The axial products and remaining descents use the
   resulting intervals. Their number is bounded by
   $4(d/(ah))^4$ plus the fixed vertex count. Keep the
   **same** interval for all traversals. Replace each
   interval of length at least $D_*$ by (3). Distinct
   intervals share no bond, even when they meet at
   endpoints. We have $h>2D_*$ eventually and each
   grid edge has at most one interior split since
   $ah\to0$ and distinct fixed vertices have positive
   separation. Each remaining nonempty shorter interval
   has an endpoint off the grid vertices on no other
   short interval. Rotate there as in step 2. These
   independent rotations treat also intervals consisting
   of a single fine bond.

Under $H$ every one of these removals is exact, by
the single-use bond property or the endpoint rotation.
Thus after restoring the common composition map the
resulting law is exactly $W_*H$ times the original
marginal on $A$. Tensoring by probability Haar and
applying a measurable map do not increase variation.
The total number of uses of (3) is at most
$C_d(1+y^{12})$. This proves (1) in both cases of §2,
with the corresponding marginal on the right.

## 4. Limits and gauge derivatives

For centered slots, Limits (1) and the fixed-level
compactness there give convergence of $\nu_{s,N}$
in variation along the selected depths. Use Translations
on each sublist. In particular the uniform bound follows
after the compensation by the integral, even though
the sum (2) may grow. Project now to any fixed measured
graph $W_0$ of Joint §1. Its Haar image stabilizes in
the sense of Joint §3, including the selected rounding
cases. This is precisely the measured coefficient at
zero elementary degree in Joint with the indicated
graph and no further averages. At this degree Sewing
(2) with the common retained start gives the **same**
limit. Explicitly, for a bounded measurable $Y$ of
$(W_0,A)$ acting on the output, the difference between
the two cutoff readings is bounded by $\|Y\|_\infty$
times the sum of (1) and the second error of Sewing (2)
at the retained choice of Joint §2. Both errors tend
to zero. This comparison does not require pointwise
conditional convergence at fixed $W_0$.

This proves agreement also for bounded functions of
averages on the retained measured graph, for example
all widths at least $h$ in Sewing with the fixed
prescriptions. For a graph growing with $N$ the
statement is comparison of the readings, with no
claim of convergence of an arbitrary moving test.
For fixed local tests Volume (2)–(3) now gives the
same four-space functional. The comparison is made
first at each period. There is no use of period
uniformity in (1). For a profile involving several
positions use the projective estimate of Limits §4
on products and its absolutely summable Fourier
extension on the compact box. The fixed-period proof
of (1) is linear with the same product of required
profile norms, so this extension preserves its estimate.

Apply the same comparison to the low-field identification
of Comparison §4, either with fixed limiting changes on
the sublists or the bounded converging coefficients
there. The field-valued substitutions retain the
stencil description in (2). An integrated scalar is
independent of the gauge arguments, including the
tangential derivatives in that proof. Use (1) for the
resulting finite list of subwords. In particular the
physical current may be used at the original start
in this gauge experiment with its **full** subtractions.

For Marked (2) at zero block source, take any finite
list of real bounded Borel functions $h_i(W_0,A)$
with real parameters $|g_i|\le T$. At coefficient
order fixed in the marks, every derivative of the
gauge-source exponential is bounded by
$$
   \exp\!\left(T\sum_{\substack{i\\\mathrm{gauge\ labels}}}
                  \|h_i\|_\infty\right)
              \prod_{\substack{i\\\mathrm{gauge\ labels}}}
                      \|h_i\|_\infty^{k_i}
$$
for derivative counts $k_i$, using $0^0=1$.
Thus (1) gives the same estimate, up to that factor,
for these derivatives. On the limiting fixed graph
the scalar coefficient at zero marks is positive and
at least the reciprocal of the displayed exponential.
Indeed the unmarked adjoint overlap vacuum gives a
probability measure with this common denominator,
as in Words, and the auxiliary kernels have unit mass.
Consequently derivatives of the logarithm at each
fixed order converge by finite polynomial operations
and division by this scalar. This conclusion concerns
ordinary gauge responses at zero block source.
A derivative at **fixed classical block field** may
also require the inverse-Hessian terms of Marked (4).

With two current marks, the microscopic representative
$O_i$ is linear in the original $\lambda$ with the
actual coefficient $u_i$ of Marked (5) in this
prescription. The centering among their slots is
exactly Marked (6). In field order the resulting
pair is
$$
      O_1O_2+
        \sum_{\substack{x\\\mathrm{microscopic\ sites}}}
               u_1(x)^TC^{-1}u_2(x)
          -O_{12}+w_{12} .                                        \tag{4}
$$
Here $O_{12}$ is the centered field term and $w_{12}$
the scalar in the actual two-label exponent of Products,
including the chosen numerical correction. If using the
low-field change, include its two-label terms there too.
Indeed the odd-source coefficient of the product is
$-O_1O_2$ and centering subtracts the displayed pairing
in that coefficient. The conversion to field order
negates the whole coefficient. This gives (4) at the
same links, also at zero vacuum Pfaffian. The gauge
responses of the **combined** expression have the
limits just proved. The individual terms need not
have limits. The argument has not put the original
elementary block field in the integral, nor has it
bounded a raw auxiliary correction to the marginal
or the unmodified bare current in physical units.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
