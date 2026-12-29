# Completing the missing singular columns at a cost per column

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9f0bddde854b762ff16a49ac9c7af0e36d6ed69d).
[Critical collision input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22a23b717a4f72eef9d9e3f7983087f81140bb83/n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229/endpoint.md),
proof **22a23b717a4f72eef9d9e3f7983087f81140bb83**.

## 1. The estimate

Use [Compression §1](compression.md) and the same centered
source convention with $q=a/\beta_N$. This extends the
[paired exterior dual](../mass_gap_d01_mixed_geometry_unbalanced_power_ultrasoft_dec29/d01-actual-quaternion-top-exterior-multi-collision-dual-dec29.md)
and [sparse top comparison](../mass_gap_d01_mixed_geometry_unbalanced_power_ultrasoft_dec29/d01-actual-weighted-low-position-transfer-sparse-top-payment-dec29.md)
of [PR 1490](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1490).
Here the transfer to the top position measure works without
a gap at the edge of the selected window. Every missing
complex singular column then has its own price.

Take a measurable event $\mathcal A$ as in Compression (1),
now at **fixed** quaternionic counts $k_+,k_-$ in the kernel
and $r$ positive pairs on each sign in $E$. A fixed bound
on these counts suffices by finite addition. Require $b\le
C a$ and $q/b\le C_*$. Denote the positive heights by
$c_1\le\cdots\le c_r$, including multiplicities. Set
$$
 n_\pm=k_\pm+r,\qquad d=n_++n_-,\qquad
 \Delta=\max_{j\le r} c_j/q,\qquad
 \rho=a(1+\log(1/a))^{\gamma/2},\qquad 0\le\gamma<1.
$$
Here $d$ counts lines, distinct from the held physical
period, and $\Delta=0$ when $r=0$.

Take a fixed number of retained rows of $B$, or all output
coefficients at the fixed resolution $s$. Include at most
one further chiral row of each sign, each of norm at most
$\sqrt q\, C_*$. These two external slots may be masked
independently at arbitrary whole heights of the actual
overlap, including zero. No spatial condition is placed
on them. On a draw, expand the **high** mixed pairs and
optional unit contacts, then use the singular basis only
on the remaining low factor. Define $V_h$ by summing
absolute values at $2r-h$ positive low complex pairs,
where $0\le h\le 2r$. Sum over the displayed output
coefficients, independent external heights, the removed
high pairs and contacts, and the choices of **sets** of
low singular columns in the determinant. Keep each
corresponding row determinant together. An expansion of
a low determinant into all of its individual monomials
is not part of $V_h$. These sums dominate the original
variation and any subsequent bounded joint tests. One has
$$
    [\mathbf1_{\mathcal A} V_0]\le C_*,
    \qquad
    [\mathbf1_{\mathcal A} V_h]\le C_*
         (\Delta_0/\rho^2)^h\quad(1\le h\le 2r),                 \tag{1}
$$
whenever $\Delta\le\Delta_0$ on $\mathcal A$.

For a sparse improvement suppose on this event one of
the two **combined** low and kernel spaces contains a unit
vector with norm at most $\tau$ off a set of sites of
physical volume at most $v\le1$. Either sign and the sites
may vary with the draw. Then
$$
      [\mathbf1_{\mathcal A} V_0]
          \le C_* \left(v^{1/4}+\tau/\rho\right).                 \tag{2}
$$
A scalar shift of the basis in a multiple height is unnecessary.
The sparse vector may mix the kernel with several positive
heights. The two rates in (1)–(2) have exponents **independent
of the total fixed rank**.

For example with any fixed $\delta>0$, suppose
$$
  c_r/q\le a^{2+\delta}\ (r>0),\qquad
       v\le a^\delta,\qquad \tau\le a^{1+\delta}.                 \tag{3}
$$
Then the entire absolute variation on this class is rapid.
For a kernel with no selected positive lines the first
condition drops out. The same conclusion under the more
general estimates requires that the small factors absorb
the stated costs. This is absolute payment on the class,
including for a comparison discrepancy, without first
subtracting two projected words. There is no lower bound
on the incidence of the class and no estimate for the
remaining gauge configurations in (3).

## 2. The physical top position measure

Choose paired orthonormal column frames $U_\pm$ for the two
combined spaces. For the moment order them by kernel and
paired singular lines of the positive form. Write
$\mu_\pm(i_1,\ldots,i_{n_\pm})$ for the complex determinant
of the submatrix of $U_\pm$ on the specified **complete**
physical row pairs. These are nonnegative, zero for a
repeated line, invariant under paired changes of frame.
Empty determinants equal one. Use the product $\mu=\mu_+\mu_-$
on the resulting $d$ labels. Fixed factorials for ordered
lists are harmless.

Write $p_\perp$ for the modulus of the vacuum on the
complement of the actual kernel. Define
$$
    z_j=q\sqrt{1-c_j^2}/c_j,\qquad
    M=p_\perp q^{k_++k_-}\prod_{j=1}^r z_j^2 .
$$
The low reading on the complete lines with weight $\sqrt q$
per slot is **exactly** $M\mu$. This follows by compulsory
saturation and the top positive mixed determinant from
[Edges §1](../overlap_adjoint_20261205/overlap_window_edges_dec28.md)
and [Frames §3](../mass_gap_d01_separated_low_frames_20261229/frames.md).
There is no high term left in this reading. Paired row
order gives the nonnegative sign, including for unequal
kernels. By Compression (2), with no remaining output, for
every fixed order $\pi$ of the $d$ labels we have
$$
  A_\pi=\sum_{\rm positions} \mu\, w_\gamma(\mathbf y_\pi),
  \qquad
     [\mathbf1_{\mathcal A} M A_\pi]
         \le C_{d,\gamma}(1+H)^d,\qquad H\ge q/b .               \tag{4}
$$
In particular the cost in (4) is uniform when $q/b$ is
uniform. The price is paid with the original full regulator,
using the bounded high form on compressed tests. Estimating
the absolute error of deleting each omitted singular column
on all sites separately would introduce a cutoff dimension
in this step.

## 3. A deterministic bound with extra unrestricted rows

In the rest of the proof divide the original row lengths
by $\sqrt q$ and use $z_j$ for mixed singular factors. Let
$A_\pm$ be arbitrary row arrays with $2n_\pm$ rows on their
signs, of counting norm at most $C_*$ per row. Call a row
regular if its squared entries are at most $C_* a^4$.
The actual normalized retained rows have this bound by
[the original path bound](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-actual-opposite-effective-invisible-height-localization-dec29.md)
and the fitted scalar in
[Interval §4](../overlap_adjoint_20261205/overlap_window_interval_dec28.md).
It remains true on restriction to any subset of sites.
All other rows, including artificial rows to be used in §4,
may be treated as unrestricted.

Apply ordinary complex Cauchy–Binet to
$\det(A_\pm U_\pm)$. On any list of $2n_\pm$ complex
coordinate rows the squared modulus of the corresponding
minor of $U_\pm$ is at most
$$
 \sum_{\substack{S\subseteq\{1,\ldots,2n_\pm\}\\ |S|=n_\pm}}
              \mu_\pm(i_S)\mu_\pm(i_{S^c}).
$$
Here each coordinate contributes the line it belongs to,
using the paired orientation even for a second partner.
This is the first identity in the paired exterior dual,
by the square of the quaternionic Gram determinant. Expand
only the determinant of the **test** entries and apply
the square-root triangle bound above. Sum the nonnegative
majorant, dropping inequalities between the two sublists.
The resulting terms have two groups on each sign, each of
$n_\pm$ test rows. A group supplies a factor
$\sum\sqrt{\mu_\pm}\prod |A_i(j_i)|$ with independent
coordinate sums, with fixed multiplicity for the partner
choices. This bounds the **whole** true determinant. The
expansion is on the physical rows, after retaining its
antisymmetry on the native columns.

Pair one group of each sign in a first half and the two
remaining groups in a second. We can exchange the groups
of either sign, as the product is unchanged. Each combined
half has $d$ rows and one weight $\sqrt{\mu}$. In each
half put an unrestricted row first when available, choosing
the order of the other rows freely. With this order $\pi$,
weighted Cauchy gives a bound for the half by
$$
 C_d \sqrt{A_\pi}\left(
     \sum_{\mathbf j}\frac{\prod_i |A_i(j_i)|^2}
                             {w_\gamma(\mathbf y_\pi)}
                  \right)^{1/2}.                                 \tag{5}
$$
We bound the last parenthesis backwards one row at a time.
An unrestricted row in first position pays at most $C_*$.
At any later position its cost is at most $C_*/\rho^2$
since $\psi_\gamma$ is increasing. A regular row at any
position costs at most $C_*$. Indeed the reciprocal of
the earlier-neighbor factor is bounded by the sum of
inverse squared clipped distances to earlier sites, so
it suffices to sum $a^4 d'(x,y)^{-2}$ in four dimensions.
The sites within distance $t\ge a$ have volume at most
$C t^4$ for $t\le1$. Summing their annuli gives a bound
$C t^2$ for the inner part, also at the mesh. The part at
unit clipped distance costs at most the fixed volume.
If the row is restricted to a set of volume $v$, the cost
is at most $C_* v^{1/2}$ by splitting at $t=v^{1/4}$,
since the outside costs $C_* v/t^2$. An empty set is
immediate. The argument remains valid at first position.

In particular, suppose there is at most one original
unrestricted row on each sign and $p$ additional unrestricted
rows distributed in any way. Put the two original rows in
different halves whenever both occur. Every additional
row costs at most one inverse $\rho$ after the square root.
Multiplying (5) for the two halves, using
$\sqrt{A_\pi A_\sigma}\le(A_\pi+A_\sigma)/2$ and summing
the fixed choices gives the pointwise inequality
$$
 M |\det(A_+ U_+)\det(A_- U_-)|
       \le C_*\,\rho^{-p}\ M \sum_\pi A_\pi.                     \tag{6}
$$
Restriction of one regular row to the sparse set gains
an additional $v^{1/4}$. This estimate permits all the
row choices to be made on the actual draw. No product
of separate gauge expectations has been used.

## 4. Completing a lower minor

Remove a matching of high mixed pairs from the original
coefficient, and all chosen contacts. For the remaining
arguments expand both signs against the kernel columns
and the selected positive singular columns. In singular
bases on the two signs the positive block can be taken
diagonal by absorbing the fixed unitary skew blocks on
one side. A term with $j=2r-h$ positive mixed pairs
has a common choice of $j$ positive complex singular indices
on both signs. The compulsory columns are all present.
The two test matrices now have just $2n_\pm-h$ rows.
The absolute scalar prefactor is
$$
 p_\perp q^{k_++k_-}\prod_{\text{used indices}} z
       = M\prod_{\text{omitted indices}} z^{-1}
       \le M(2\Delta_0)^h .
$$
Each $z_j$ occurs twice on the full list. The inequality
holds since $c_j\le C a$ and the cutoff is sufficiently late.
This is the rectangular determinant expansion with compulsory
columns, also when a fixed kernel prevents an ordinary inverse.

On **each** sign append the $h$ rows dual to precisely its
missing columns, using their adjoints in the physical Hilbert
space. They have norm one, their restriction to the full
frame is the corresponding identity rows, and expansion on
those rows gives exactly the original smaller determinant
up to sign. Equation (6) therefore applies with **$p=2h$**.
No smallness condition on the location at which a missing
column is supported has been used. This gives (1) by (4).
A change of paired unitary basis in the positive skew blocks
costs no factor in (6), since it uses the whole completed
determinant. Equivalently use the adjoints of the missing
columns in those bases and take the modulus after rotation
back to the paired frame.

Here are the remaining counts in detail. There are finitely
many low indices, compulsory columns and matchings at fixed
rank and degree. Every external slot remaining in a low
determinant has only zero or one of at most $r$ positive
heights, always projected on the full original tie.
These projections are norm contractions. The absolute sum
on a removed high mixed edge is at most $H$ times the
normalized endpoint norms, using orthogonality at its
positive heights. A unit contact costs at most $q$ times
the same norm product, including at a repeated height.
This follows from the original contact form of Edges (1).
Any contact on zero wedges to zero with the compulsory top.
When both external rows lie on the same removed edge the
two heights are forced equal. Otherwise the removed edges
are disjoint, so their height sums factor pointwise. A bare
word is first expanded by its contacts and then by its high
centered pairs. These arguments cover all retained subsets
and their fixed finite permutations. All use the actual
original $B$ on every unaltered output slot.

## 5. Only one extra row for an almost localized vector

Take the top term $h=0$. Change the basis on the sign with
the sparse unit vector so its first quaternionic line is
the span of that vector and its partner. Both are supported
up to $\tau$ off the set, and the same bound holds on the
entire unit sphere of the line. Indeed the restriction to
the complement commutes with the partner operation, and
the two restricted vectors are orthogonal with equal norm.

On this sign split every remaining regular retained row
into its parts inside and outside the set. Any term with
one row inside gains $v^{1/4}$ by (6) with $p=0$.
On the term with all such rows outside, take a unit
column $l$ of the first line annihilated by the external
row if present. This is possible because that line has
**two** complex dimensions and there is at most one
external row here. Use $l$ and its partner as the first
pair. This choice is made separately for each projected
external row. Each entry of the first column belonging
to a regular test row is now at most $C_*\tau$ by
Cauchy–Schwarz. The possible external entry is zero.

Expand along this single column. Every cofactor that
remains equals a full determinant with the corresponding
regular row replaced by $l^\dagger$, up to sign. That
replacement is just **one** additional unrestricted row
in (6). Thus the all-outside contribution costs at most
$C_*(\tau/\rho)M\sum_\pi A_\pi$. Together with the
inside terms and (4), this proves (2), also when all
regular rows on this sign lie outside a kernel direction
in a singular coefficient.

This argument uses the determinant at full low saturation
for the basis change mixing heights. The masks have
already acted on the actual external rows. It does not
rotate an independently specified sharp physical mask.
The bound for lower saturation in §4 used only the
singular bases and the completed determinant.

Signed by OpenAI Codex GPT-6 under Li Botao.
