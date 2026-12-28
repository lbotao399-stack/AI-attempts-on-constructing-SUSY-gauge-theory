# The linear insertion and the gauge equation on the measured ray family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **d183397cc627d42af73e3311c399e582060f92a0**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the hypotheses of Nested and the lift of RayWard. Use the original physical separation only in the gauge equation argument of §4.

* [Nested](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [RayWard](overlap_measured_rays_dec27.md)
  **d53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1**.
* [Endpoint](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Averages](overlap_reconstruction_averages_dec27.md)
  **1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
* [Release](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Mixed](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Surface](overlap_equation_surface_dec27.md)
  **dec8a4358d5bcbaa4e84778b59b14ddf8fda793e**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Hits](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Remainder](overlap_equation_gauge_dec27.md)
  **232e958729f7372077482b5c6c944956b7b68348**.
* [Odd](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [Cells](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Passage](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Support](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Hybrid](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [DD](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Rough](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
* [Break](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.

## 1. Which outputs we estimate

Take the entire list of Nested §1 and add
the fixed-anchor rays of Table with either
kind of source. Keep $a=a_N$, $M=a_0/a$,
$y=x_N$, $D_*=\lceil y^6\rceil$, the real
history, fixed period $d$ and fixed output
$t$ there. Use $\nu^0$ for the coefficient
with the direct hits of elementary rows on
the one physical insertion omitted. As in
Nested allow either choice on mixed elementary
output blocks. Other elementary incidences,
the equation correction and the common
noise are unchanged.

For any linear $U$ of Force §1 we have
$$
 \boxed{\displaystyle
  \left\|\nu^0(U)-
   \bar E_< W_*(P E_\ge\,dH)\otimes\nu(U)\right\|_{\rm inv}
                        \le C_{t,d} e^{-c y^{1/40}}.}               \tag{1}
$$
The notation and the auxiliary projection
are those of Nested (1), with $P$ now
including the equal-anchor ray pairings
of Table. The full version for such $U$
including direct hits follows with the
same rate by Nested §5.

The other estimate uses the full gauge
equation $\mathcal E_2$ of Remainder, the
multiplier $Z_N=k_1/(a_N\Lambda_N)$ there,
and $\sigma=1,\chi_N,1-\chi_N$ for the
whole, failed and successful parts on the
same complete site rows. Use now the
retained physical polynomial list $I$
of Remainder §1 with closed supports at a
fixed positive distance from the profile
of the equation. Take $t$ sufficiently
large for this distance. There is no
separation from an elementary measurement.
Apply the retained operators and take
the physical coefficient as there, with
no further auxiliary reading. For
$S_N=\exp((\log\log y)^2)$ and $0<\epsilon<1$
we obtain
$$
 \boxed{\displaystyle
 \|\nu^0(Z_N\sigma\mathcal E_2,I)\|_{\rm TV}
   \le C_{t,d,I,\epsilon}
       \left(a^{1/5}
           +\mathbf1_{\{\sigma\ne1\}} e^{-S_N^{2-\epsilon}}\right).} \tag{2}
$$
Total variation is on $W$. Both results
apply separately to the indicated charges.

## 2. Ray pairs in a scalar multiplier

Use $m,i,j$ of Nested §2, with $k=0$,
so $i+j=m$. Expand all the scalar factors
and the averages by positions, with the
bounds in that section. At fixed endpoints
the integrated norm for a full linear
$U$ and $i$ additional centered coordinates
is at most $C_\epsilon M^{1+\epsilon}$
for every $\epsilon>0$ by Force (2), before
placing the output multiplications. Use
Retained (7) on these multiplications in
the absolute integral and keep the weights
in Nested (3). This estimate tolerates
every bounded multiplier of the history.

First suppose $m=0$. For each actual pair
in Nested (2) with a ray and an unequal
anchor or a grid, fix all other positions.
Use RayWard (1) at the same site, including
every other polygon, ray and grid run in
the prescribed walks. Off the exceptional
set the one free adjoint average is zero
to any power accuracy by Source §2.
The exceptional sites with the absolute
pair weights cost at most $C(1+y)^C a^2$.
With the linear estimate this leaves
$C_\epsilon a^{1-\epsilon}$ after decreasing
intermediate losses. At equal anchors the
transports cancel identically, with the
specified spin convention. This applies
also to the fine ordinary half form. Thus,
apart from these errors, no scalar factor
reads a ray. Use Nested §§3–4 with $m=0$
on the remaining multipliers. Constants
from equal-anchor terms are their original
discrete contractions. Any ordinary fine
pair still has its factor $a$. This gives
the comparison in (1) on this part.

## 3. The unpaired elementary paths at a linear insertion

Apply Endpoint with $q=1/4$ before using
the absolute estimate of §2. This gives
the exponent
$$
       \frac{3m}8+\frac{15}8\mathbf1_{\{m\ {\rm odd}\}}
                      +\frac{3j}2-1                               \tag{3}
$$
apart from arbitrarily small losses.
For $m\ge1$ it suffices except at
$m=2,j=0$. Here only a reciprocal pair
of witnesses needs attention, since two
deletions would give $9/2$ before the
linear cost. Keep all reciprocal pairs,
using both variable paths alone for
this restriction. Other positions were
already covered by (3) with the deletion
improvement or by the free-path estimate.

The reciprocal restriction does not involve
a scalar site. Thus at each fixed endpoint
pair the argument of §2 removes every scalar
pair involving rays except identical transports,
with absolute exceptional fraction
$C(1+y)^C a^2$. The weight of the reciprocal
pairs is at most $C(1+y)^C a^{3/4}$
independently of the scalar site. Hence this
operation is again sufficient. The fixed
walks remaining besides $W$ have polynomially
many straight runs.

If neither unpaired path is a ray, Networks
(1) with $i=2$ suffices already with the
$3/4$ exponent. If just one is a ray,
the grid-path argument of RayWard §1
allows an arbitrary second endpoint here.
Indeed it only counts the number of
parallel runs on that grid path, with no
use of the endpoint separation. Thus
outside exceptional first volume
$C(1+y)^C a^2$ there is a free stretch.
For rays with distinct anchors the volume
is at most $C(1+y)^C a^{3/4}$ by RayWard
(5). For a common anchor it is at most
$C(1+y)^C a^{1/2}$ by RayWard (6). Each
volume multiplies the reciprocal bound,
dropping the arrow from the restricted
endpoint as in Endpoint §3. Even with the
weakest volume, the exponent including
the linear cost is
$$
                        3/4+1/2-1=1/4 .
$$
For a free stretch use the zero mean as
in §2. In the remaining common-anchor
case the projection of RayWard §3 leaves
one short interval with the two microscopic
coordinates and the original summed
$U$. The rotation of the common prefix
was removed on the actual marginal with
both coordinates prescribed. It did not
restrict roots of $U$. Apply Networks (1)
with $i=2,j=0$ on this marginal, retaining
all other products and the short interval.
This gives a total error at most
$C_\delta e^{C_\delta y^\delta}a^{3/4}$.
The other powers above cover a bound
$C a^{1/5}$. This proves (1) without
claiming Networks (1) on a list of
$a^{-1/4}$ separate additional arguments.

## 4. Cutting all the long pieces before the gauge equation

For $\sigma=\chi_N$ subtract the linear
insertion in Surface (3) with its original
prefactor and root sum. For $1-\chi_N$
subtract its negative, and for $\sigma=1$
subtract zero. Call the resulting row $R$
as in Remainder §2. Keep the physical
test on every root.

The subtracted row itself obeys (1).
Here are the input checks for that use.
The site coefficient has absolute bound
$C_\delta M^{1/2} e^{C_\delta y^\delta}$
in a window of radius at most $b_N+C$
with $b_N=\lceil(\log y)^2\rceil$. The reading at the first push
is entirely in the failed group, with
the gain of Surface §4. Its extra value
and support costs, including the factors
of the angular polynomial, are paid by
that gain. The value in the first
integration is held on the assigned
group, also for intersections with the
other labels. Force (2) applies by
Surface §4. In Release §2 the input is
the failed charge-minus row there with
zero good part, and its reflected charge
for the other spin. The same first-step
estimate and subsequent column recursion
give Release (2) for the full descendants
of an ancestor. The other uses in Release
§§3–4 and Networks are the microscopic
window, the absolute site cost, and the
truncations. No differentiated face tail
is needed on this bounded ordinary row.
The argument for (1) therefore applies,
and its marginal on $A$ is bounded by
$C_\epsilon e^{-S_N^{2-\epsilon}}$ by
Surface §4. The comparison multiplier
has bounded norm, and $y^{1/40}$ exceeds
any fixed power of $S_N$ eventually.

Consider $R$ with no direct hits. Apply
Endpoint §§1–2 at fixed sites and with
all other walks, **before** the following
split. For the remaining positions we
now give a bound on the same coefficient.
Split every walk including every tick
of the polygons and of the rays, at the
ends of all collinear runs on each periodic
line. Keep one variable per resulting
interval, common to repetitions and reversals.
The total number of intervals is at most
$C(1+y)^C(1+\lceil a^{-1/4}\rceil)$, since
there is a linear number of pieces on each
line in the number of original ends there.
A periodic cut adds at most one per line.

For every interval of length at least
$4D_*$ replace its product by independent
Haar using Source §2, taking a half-circuit
where necessary. As in Networks §4 expand
the original row and keep first-step windows
of the output columns only in this use.
The linear and cubic expansions have the
polynomial bounds of Force §2, Hits §2
and Remainder §2. So the total error is
below $C_P a^P$ for every prescribed $P$
after all expansions and site counts. The
same replacement works for the surface
insertion, which now means its ordinary
version. No derivative of the Borel test
is used. At the end integrate the independent
variables against the original compositions.
This leaves a bounded coefficient of only
the short products and the original
microscopic and output slots at the specified
positions. Keep the latter slots in their
actual order with their original dependence
on the histories. Restore the untruncated
row on this marginal before any use of the
gauge equation. The Haar comparison and
restoration have no dependence on a
restriction of the physical roots.

There are at most $C(1+y)^C M^{1/4}$
fine bonds left to read. Including all
their $y^3$ neighborhoods, the endpoints
of the specified coordinates and hits
and the link placement margin of Remainder
§2 gives a count of near roots at most
$$
                             C(1+y)^C M^{1/4}.
$$
The near estimate of Remainder (3) at one
root uses at most $C_\epsilon M^{1/2+\epsilon}$
for the coefficients and Retained for the
centered slots. When $i$ is even, the latter
list is **odd**, as both one and three
original letters have that parity. Apply
Odd (3) on this list before the retained
operators, in addition to Retained (7) on
the $j$ multiplications. Thus, apart from
the powers of Nested (3), the total near
cost is at most
$$
         C_\epsilon M^{3/4+\epsilon
                           -(3/2-10^{-6})\mathbf1_{\{i\ {\rm even}\}}}.
                                                                    \tag{4}
$$
The roots are selected by the read set
before taking the absolute microscopic
bounds. The face and kernel truncation
errors are allowed on just such subsets.

On the far part use the **full** signed
identity of Remainder §2. In detail apply
the retained operators of $I$, then
integrate unused draws. By the positive
physical separation all stencils and
ends of their columns, including the
chosen output hits, have the buffers of
DD §2 away from the physical root.
Their coefficients after this operation
are independent of the varied bond.
The remaining measured coefficient
depends only on the specified short
products, also independent of that bond.
The remaining centered word has its
extra endpoints outside the $y^3/2$
neighborhood. The deletion terms in
Remainder (4) therefore cost at most
$C M^C e^{-c y^3}$ including any
fixed polynomial counts. The derivative
of the root mask is exactly the surface
insertion with its corresponding sign,
replaced on these same roots by Surface
§3 to arbitrary power accuracy. It cancels
the subtracted row there. This proof
applies to each charged part by the
word projection of Remainder §2. All
fixed Haar variables are by now either
integrated or independent of the full
remaining argument. In particular the
derivative of an auxiliary likelihood
against a test reading the varied bond
has never been set to zero.

Combine (4) with Endpoint (2). At $m=0$
the exponent of $a$ is at least
$3/4-10^{-6}-\epsilon$. At $m>0$ use
$$
 \frac{3m}8+\frac{15}8\mathbf1_{\{m\ {\rm odd}\}}
     +\frac{3j}2-\frac34
       +(3/2-10^{-6})\mathbf1_{\{i\ {\rm even}\}}
$$
before arbitrarily small losses. For odd
$m$ the first two terms give at least
$9/4$. For even $m$ either $j\ge1$ or
$i$ is even. All terms suffice for the
power in (2). Restore the subtracted
ordinary row using (1). For a joint
smooth test use Hybrid §4 on the fixed
positive margin, including all sublist
terms of Products. This gives (2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
