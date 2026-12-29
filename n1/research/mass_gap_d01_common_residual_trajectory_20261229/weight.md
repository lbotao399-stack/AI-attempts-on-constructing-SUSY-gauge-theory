# The fixed Ward prescription on this sequence

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

This answers the additional
[weight and disk question](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1611#issuecomment-8188422649).
It is part of [Trajectory](trajectory.md), including its
definition of $U$. The acceptance option used here is
[B08.3, first clause](../../milestones/catalog.md#b083)
and [B08.4, first clause](../../milestones/catalog.md#b084).
We do not invoke a Wilson-only exception.

## 1. Choice in B08.1

For **this** compatible replacement of the adjoint trajectory
declare the weight to be the single smooth $\varphi$ of
[Weight (1), §3](../overlap_adjoint_20261205/KineticTransport/weight.md).
It realizes the nonvanishing conditions of
[Ward §§4–5](../mass_gap_d01_vanishing_sea_mass_20261229/ward.md). This changes the particular weight
from the positive part of the quadratic in the earlier record.
The claim here does not include control of the massive determinant
of the Ward system for that quadratic. We keep the same local
two-row prescription of [AP Ward §1](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md)
and use the choice of weights allowed in its §4. The weight is
fixed once and for all accepted cutoffs, periods and both
distances. There is no reweighting based on the value of a
massive reading.

In detail, take the rational $r=\rho_0$ there, $0<r\le1/4$,
satisfying the strict small-distance choices of Ward.
The support is $K_r$, centered at $r e_4$ with radius $r/4$,
with strictly positive interior values and zero boundary
values. The two tests are $\varphi(y)$ and $\varphi(y/d)$.
Use the indicated lifts, antiperiodic extension, central
differences in **lattice** units, the two sink traces against
$\chi_{\rm cl}(0)$, the clover normalization and full
$B-2m\chi_{\rm cl}$ of AP Ward. In particular, for either test,

$$
 s_i+A\tau_i+\mathfrak m c_i=0,\qquad
 \delta=c_1\tau_2-c_2\tau_1,\qquad
 P=s_2\tau_1-s_1\tau_2,\qquad
       \frac{\mathfrak m}{a}=\frac{\bar P}{\bar\delta}
                           =\frac{P}{a\delta}.
$$

Use this quotient only with $a>0$, $\mathcal Z_m\ne0$ and
$\delta\ne0$. The bars are exactly those of Ward §1. All
normalizations and derivatives are taken on the *whole*
polynomial. For a parameter $p$, if $\mathcal F$ denotes a
coefficient divided by $\mathcal Z_m$, its derivative is
$(\partial_p \mathrm{Num}-\mathcal F\,\partial_p\mathcal Z_m)/
\mathcal Z_m$. For fixed spacing,
$\partial_p(\mathfrak m/a)=(\delta\partial_p P-
P\partial_p\delta)/(a\delta^2)$. Use both varied factors in
each product and all explicit variations of the insertion,
including its contacts and the mass in the action, by
[the finite response](../overlap_adjoint_20261205/ward_mass_response.md).
Changing a fixed test weight changes this finite linear
combination and nothing in the differentiation rule. All its
values are deterministic. No derivative of a choice of
subsequence, test domain or clipping predicate is taken.

## 2. Quantifier order and the target exclusions

Use the stronger choice of order proved in
[Weight §§1–3](../overlap_adjoint_20261205/KineticTransport/weight.md)
and [Calibration §§1–3](../overlap_adjoint_20261205/KineticTransport/calibration.md).
Here is how its quantifiers enter. First fix $r$
and increase the minimum cutoff and side to
satisfy the two support constraints, including
$a\le r/16$ and the mesh threshold in AP Ward (9).
At every such finite regulator the possible
restrictions of the weight to either rational
mesh are in an explicitly enumerable finite set
of rational arrays, independently of the target.
Indeed each rational point sees only finitely
many terms of Weight (1). They are nonnegative,
with positive interior values. AP Ward (9)
gives the free-limit nonzeros for each of them.
Remove the inverse images of their exceptional
sets, a countable union, in the target interval
with the two-sided slope bounds of the original
fit. Intersect with the full-measure sets used
for the selected target and periods.

The table of Weight (3) does not yet require
a sign choice. Its countable target-dependent
subselection and the independent signs in
Weight §3 give a set of signs of full measure
whose sections have full target measure. Take
**one** such sign sequence before choosing
$x_*$. The resulting test detects both nonzero
functionals of Ward (7) at both scales on the
selected tail. The limits are preserved by
further extraction. This is an existential
choice. It is used unchanged in the finite
calibrations of both the reference and massive
readings. In particular the reference derivative
of AP Ward (10), the absolute cubature and the
domain in [Tube (3)–(4)](../overlap_adjoint_20261205/KineticTransport/tube.md)
apply on the fixed-bare-coupling sequence
here. No use is made of a kinetic refit in
this argument. The following extra disk
estimate works independently once the
weight and the two limiting nonzeros
are fixed.

## 3. Absolute margin on the domain actually used

Here are explicit inequalities specifying a disk. For
each fixed period let $r_d>0$ be smaller than the
normalized disk of [Ball (4)](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md),
for example a quarter of the minimum of
$(r_{\rm ball}/8)\exp(-(M'+w_0)V_0)$ there and the
local inverse radius of Ball (5). Use also the smaller
Refit disk of [Trajectory (1)](trajectory.md).
All six barred readings at either scale have absolute
value at most $A_N\ge1$ on $|U|\le r_d$, where
$A_N\le E_N$. This is the complex bound preceding
[Ward (3)](../mass_gap_d01_vanishing_sea_mass_20261229/ward.md), with the supports still separated.
A finite enlargement of $A_N$ suffices for the two
profiles and six readings. Use $c_d>0$ of Ward §6
for both distances and let

$$
  D_N=\min(1,c_d^2|b_+ b_-|^2),\qquad
  \sigma_N=\frac{r_d D_N}{32 A_N^2}.
$$

The two $b$'s are the Weyl transports of Ward §3,
not the mass tangent. For all sufficiently late
selected depths $D_N^{-1}\le E_N$ by Transport.
The initial determinant has modulus at least $D_N$,
since $\bar c_1=\bar\tau_2=0$ at the reference.
On $|U|\le r_d/2$ each entry changes from its
central value by at most $2A_N|U|/r_d$. Thus
either polynomial changes by at most
$8 A_N^2 |U|/r_d$. On the disk $|U|\le\sigma_N$
we have, in the original units,
$$
 |\delta|\ge\tfrac34 a^{15}D_N,\qquad
 \left|\frac{\mathfrak m}{a}\right|
       \le\frac{16 A_N^2}{r_d D_N}|U| .                              \tag{1}
$$
This uses $\bar P(0)=0$. The quotient is bounded
by one there, so its derivative with respect to $U$
is at most $2/\sigma_N$ on the half disk. Take the
onset so $a\rho/b_n\le\sigma_N/4$. Such an onset
exists because $1/\sigma_N\le E_N$ and
$a/b_n\le C(1+n)$ on a plateau. Thus the **whole**
segment to the chosen mass, with a complex
neighborhood, lies in both physical domains.
An open neighborhood in the inverse gauge
coupling also exists at every one of these
finite cutoffs by continuity and compactness of
the closed segment. No such displacement is
needed for (1).

The constants are estimates in terms of the
selected nonzero continuum readings. There is
no algorithm here for their onsets. The change
of test cannot be justified by nonvanishing at
individual cutoffs alone. The lower bound just
proved is what permits the quantitative residual
on the selected family. This settles the physical
conditioning actually used in B08.2, the residual
alternative of the full B08.3 and its use in
B08.4. The same denominator and same test enter
B08.5, B09 and C16 in [Trajectory](trajectory.md)
and [Chirality](chirality.md). The derivative
comparison near the reference root in AP Common
is still available at each finite cutoff. Its
possibly smaller disk is not used to tune this
positive mass.
