# The original positive sea, two endpoints and joint height masks

[Overview](README.md) · [Exact](recovery.md) · [Finite range](local.md)

Use the [measured experiment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18406fd028a7b05ea74ceade39e4985f20850085/n1/research/mass_gap_u12_original_link_ward_20261229/SeaExperiment.lean)
of [#1665](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1665).
The measure $\mu$ is the same probability on the full recorded history.
It tilts the original law with Haar link marginal by the original
gauge density times the physical vacuum at $0<m\le1$ with the
corresponding normalization. The link marginal after tilting is the
physical sea. There is no independence requirement on the remaining
coordinates. All row norms below are counting norms.

## 1. Which quantity changes

Let $D_m=D+m(1-D)$, $K_m=(1-D)D_m^{-1}$ and
$E_t=\mathbf1_{\{t\}}(D^\dagger D)$ at a **squared** height $t$.
At fine flag $b\in\{0,1\}$ the ordinary displayed line is
$$
 L_t(u,v)=u E_t\big((1-m)K_m+b\,1\big)C^{-1}v^T .
$$
This is the [original definition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18406fd028a7b05ea74ceade39e4985f20850085/n1/research/mass_gap_u12_original_link_ward_20261229/SeaMarked.lean).
The two flags give the centered and full inverse readings respectively.
For separate centered and unit terms keep each in its original position.
The bilinear pairing uses the **transpose** of the second row.
[SharpSeaSpace](SharpSeaSpace.lean) identifies the two realizations of
the squared height. A whole eigenspace is one height even at a collision.

Set $\widetilde L_t=L_t(uT,vT)$ with $T$ an input pullback. The
[substitution](SharpSeaExperiment.lean) changes the comparison
arguments only. It keeps the draw, normalized law, signed original
word and nonspectral contacts, including the terms with the incident
equation, the shifted ordinary row and the measured birth. It does
not recompute the vacuum on compressed links. For $T=DB$ in output
notation the displayed matrix can equivalently be read on the two
outputs with rows $uD,vD$ and middle matrix
$B E_t((1-m)K_m+b\,1)C^{-1}B^T$. For the exact method replace $B$
in this last factorization by its full normalized map.
Neither factorization moves $E_t$ across $B$.

The pinned height estimate gives
$$
 \sqrt{t+m^2(1-t)}\,|L_t(u,v)|\le\|uE_t\|\|vE_t\| .
$$
The square root is at least $m$ and at least $\sqrt t$.
Summing on any set with floor $d$ thus costs at most
$d^{-1}\|u\|\|v\|$. A marked unit separately satisfies the
same estimate for $d\le1$ by the charge isometry. Parseval is
applied to the full low and high spaces before any masks are imposed.

## 2. The per-line prices

Assume $\|u\|,\|v\|\le R_0$ and set $C(K)=(1+K^2)R_0^2$.
On a draw with $\|T\|\le K$,
$$
   \sum_t\big(|L_t|+|\widetilde L_t|\big)\le m^{-1}C(K).             \tag{1}
$$
[Leg caps](SharpSeaLegs.lean) proves this with the same row
bounds on every retained position. It controls a failed comparison.

Suppose on successful draws $\|T\|\le L$ and
$\|(1-T)\mathbf1_{[0,d^2]}(H)\|\le e$.
For energy above $d^2$ bound both terms by the high floor.
For the low part put $M=(1-T)\mathbf1_{[0,d^2]}(H)$.
Then $T+M$ reproduces each low eigenspace. The first endpoint
cost is therefore the height sum for $uM,v$. By skew symmetry
the second costs the one for $vM,uT$. [Exact endpoints](SharpSeaMark.lean)
and [residual endpoints](SharpSeaRepair.lean) implement this
without assuming that $T$ commutes with the charge or any projector.
The low charge uses $\|M\|\le e$.
[The resulting variation](SharpSeaFinite.lean) is
$$
    \sum_t |L_t-\widetilde L_t|
     \le d^{-1}C(L) + m^{-1} e(1+L)R_0^2 .                           \tag{2}
$$
The auxiliary $M$ occurs only in the proof.

Let $\mathcal B$ contain the failed histories up to a null set.
Integrate (2) and add $\mu(\mathcal B)m^{-1}C(K)$ from (1).
The [exact reading](SharpSeaMain.lean) allows $d=h$, $e=0$,
$K=L$ with $(1-c^2)L^2\ge1$. Its actual failure test is
$\|(1-P)E\|>c$. This Borel event has mass at most that of any
geometric exception outside which the calibrated exposure holds.
The exact map is bounded even on histories without a calibration.

The [iterated reading](SharpSeaRawMain.lean) uses $d=h/2$,
$e=r^j+\delta/(1-r)$, $K=\sqrt j$ and $(1-r^2)L^2\ge1$.
It uses the measurable exceptional set directly, with calibration
and filter contractivity on all histories. The whole estimate is
against the same probability, even when the successful histories
are chosen by a condition on the links, paths and later noise jointly.
The wave cancels in the pullback, and its inverse is explicit in
the output coefficient.

## 3. Summing independent height coordinates

Index the positions of one fixed matching by a finite set $J$ of
size $k$. For $j\in J$ let $A_j(t),B_j(t)$ be its two displayed
lines, and let $b_j$ bound the mean of the single-line variation.
Put $M_0=m^{-1}C(K)$. For a joint multiplier $w$ of modulus at
most $L_0$ the [weighted telescope](SharpSeaTelescope.lean) and
[joint bound](SharpSeaJoint.lean) give an integrable majorant for
$$
 \sum_{\mathbf t}
  \left|w(\mathbf t)\prod_j A_j(t_j)
                -w(\mathbf t)\prod_j B_j(t_j)\right|
$$
whose integral is at most
$$
             L_0\,M_0^{\,k-1}\sum_j b_j .                           \tag{3}
$$
At $k=0$ the difference vanishes. Indeed, telescope one factor
at a time and apply (1) to the other factors after taking the
pointwise supremum bound on the multiplier. This leaves exactly
one difference on each summand. The indices can repeat rows,
masks can identify levels, and the multiplier can also depend on
the draw. Integrability of the majorant follows from the
[measurable height sums](SharpSeaHistory.lean). No measurability
of a supremum over arbitrary masks is needed.
[Paid.read and Paid.signed](SharpSeaReceipt.lean) give the integral
statements when the corresponding test is measurable.

For a fixed degree use (3) on each matching and each prescribed
contact pattern, then the triangle inequality for the signed sum.
Nonspectral factors with known bounds enter $L_0$. A finite number
of uncut lines can be included by summing their heights. The proof
does not count the number of spectral levels. It retains the degree
dependence and the mass floors. It does not bound a growing exterior
catalogue by a fixed-degree constant.

## 4. Application on the selected trajectory

This paragraph uses the analytic estimates of
[History](../overlap_adjoint_20261205/MovingObserver/history.md),
[Angle](../overlap_adjoint_20261205/MovingObserver/angle.md),
[Sources](../overlap_adjoint_20261205/MovingObserver/sources.md) and
[Sharp](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md).
Their inputs are required here. Fix the physical period, retained
level, budget and degree first. On the terminal plateau let
$h=a^{1-1/512}$ and $c^2=y^{-16\gamma}$. The same exceptional set
has probability at most $a^{1/128}$ before the later weakening to
$a^{1/256}$. The output-to-input dimension fraction is at most
$y^{-3\gamma}$ eventually. The physical squared kernel floor on
success is $(1-c^2)a^{-1/256}$.

By [Columns](../mass_gap_d01_vanishing_sea_mass_20261229/columns.md)
and [Paths](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md)
we may take $R_0^2\le a P_N$ for the prescribed ordinary rows,
and the fixed contact and coefficient costs are polynomial $P_N$
in the candidate depth $N$. For both rules $L=\sqrt2$ works
eventually. The [local choice](local.md) gives $e\le a$ and
$j=O(\log(1/a))$, so $K^2$ is polynomial also. At $m=a\rho$,
(1) costs at most $P_N/\rho$ and the expectation in (2), including
failure, costs at most
$$
       P_N\big(a^{1/512}+\rho^{-1}(a+a^{1/256})\big).
$$
A line required to have height above $h/2$ costs at most
$P_N a^{1/512}$ even without a difference, by the high floor in
(1). These estimates apply as well to a separate fine unit by its
unit bound and the same residual argument. A fixed number of
combinations and (3) therefore cost at most
$P_N\rho^{-k'}a^{1/512}$ for some fixed $k'$.

With $\rho=L_{\rm step}^{-\lceil\sqrt{\lceil N^\theta\rceil}\rceil}$
and $0<\theta<1$ this is at most $a^{1/1024}$ eventually by
[Start (2)](../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
The same conclusion holds for the original absolute weight of a
failure, via (1) and its probability. Increase the onset for the
finite budget before choosing the cutoff, following
[the common selection](../overlap_adjoint_20261205/MovingObserver/sources.md).
The comparison survives the subsequent period choice. Constants
may depend on the period before the cutoff limit. None of these
error estimates gives a constant absolute bound on the unchanged
critical-height contribution.
