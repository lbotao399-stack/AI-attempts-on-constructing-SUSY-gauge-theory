# The first extra Majorana pair at zero mass

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· supplier to [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· `overlap-formal-center-sector-20261230` · `adjoint_overlap` · D11/A09
· Renko6626, human operator · OpenAI Codex · 30 December 2026.
Independent local research under `actual_higher_saturation_budget`.
The maintainer retains [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).

[Budget proof](Budget.md) · [Hard-band obstruction](UV.md) ·
[One-link comparison](Opening.md) · [Reproduction and scope](Build.md) ·
[Pins](pins.json) · [Full Lean log](replay.txt)

## Results and remaining question

The first unresolved low deletion in `actual_weighted_contact_moments`
(M, `7ee01532cbae1dd07158ccf0e82a0d19b193ae15`)
is $B_{h+1}$ in the sector with index parity $h=0,1$.
It is $B_1$ in even labels and $B_2$ in odd labels, where one
compulsory zero pair has already been used. We retain the next
deletion $B_{h+2}$ to separate its protected kernel contribution.
**Uniform boundedness of the general $B_{h+1}/z_h$ remains open.**

At fixed links write $G=D^\dagger D$, $c_j=[m^j]\operatorname{Pf}(CD_m)$,
$z_j=\int c_j\,d\mu_B$, $q=\dim_{\mathbb C}\ker D/2$.
Order the singular values $\sigma_i$ once per skew pair. With
$H_l=\prod_{i>l}\sigma_i$, $B_l=a^l\int_{\sigma_l\le a} H_l\,d\mu_B$
for $l\ge1$. There is no removal of unselected hard factors.

* **An obstruction on the actual law.** On every admitted field with
  even $N\ge4$, more than $V/4$ interior quartets have squared
  height in $[1/64,63/64]$, $V=N^4$. This band alone contributes
  at least $(V/16)c_h$ to $c_{h+2}$. All quartets give
  $z_{h+2}\ge(V/9)z_h$. The unrestricted coefficient comparison for
  $B_{h+1}$ therefore costs at least
  $a^{h+1}\sqrt{z_h z_{h+2}}\ge a^{h-1}d^2 z_h/3$.
  In even labels with $z_0>0$ this diverges in vacuum units even at
  fixed physical side $d$. For $h=1$ this lower bound grows on
  expanding sides if $z_1>0$. It gives a constant at fixed $d$.
  The proof strengthens prior bulk and rank estimates,
  identified in [UV](UV.md). The divergence concerns the unrestricted
  comparison only.
* **A decreasing subtraction under Haar.** Define
  $R_L=c_{h+2}-c_h\sum_{k=1}^L(\operatorname{Tr}((I-G)^k)-2h)/4$,
  $J_L=\int R_L\,d\mu_B$.
  $R_L$ is nonnegative and decreasing, including rank changes.
  At $L+1=\lfloor1/(2a^2)\rfloor$, the hard interval above contributes
  at most $192V e^{-1/(256a^2)}c_h$,
  $B_{h+1}\le a^{h+1}\sqrt{2z_h(J_L-J_\infty)}$ and
  $B_{h+2}\le 2a^{h+2}J_L$. Here $J_\infty$ is the exact extra-zero
  term at $q=h+2$. Equation (4) of [Budget](Budget.md) further
  reduces the first deletion to a finite trace test using only
  $c_h\,d\mu_B$, with no multiplicity loss, and specifies the tail
  comparison needed in each law.
* **Physical rows.** At $2(h+1)$ surplus ordinary slots, the
  grouped variation integrated with mixed minors is bounded by
  $C a^{h+1}\beta^{\nu_Y/2}d^{-4h}z_h$ for single-chirality tags
  with both chirality counts even. This includes the pressure-free
  all-polar case. On the fitted selection the leading term improves
  to $C a^{h+1}\delta^{2h}d^{-4h}z_h$ plus an exceptional remainder
  in untwisted units. For arbitrary spin, (7)–(10) give a smaller
  translated local spectral test. In the even case this gains a
  factor $O(d^{-2})$ in the square-root bound for the low term.
* **Opening at a single link.** [Opening](Opening.md) (O6)–(O13)
  bound part of the true low integral by $C z_h$, using the
  quantitative one-link lemmas at `4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf`.
  The modification counts competing **local** band masses at the
  endpoint across a grid of opening scales. A separate test uses
  the persistent odd kernel pair. The coverage lower bound (O9)
  is missing. No probability lower bound follows from the algebraic
  separation example.

The ordered-deletion claims use the [support parity](../../overlap_d11_nonexact_center_flux_20261226/anchors.md)
$q\equiv h\bmod 2$ imported there from the index analysis, or apply
on the indicated strata. The finite Lean subtraction does not need
this topological input. Algebraically $h=0,q=1$ would have
$c_0=c_2=0$ and $H_1>0$, illustrating the need for parity when passing
to the ordered products.

## Law, source conventions and geometry

Use the original periodic fundamental $SU(2)$ links, real adjoint
matter, closed binary background with periods $b_{ij}$,
$h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod2$,
equal even sides $N$ and all four AP fermion seams. The product
probability Haar density is
$g_B=\prod_f W_\beta((-1)^{B_f}U_f)$ with
$W_\beta(X)=e^{\beta\operatorname{Tr}X/2}\,w(X)$ and the original
[smooth collar](../../overlap_adjoint_20261205/gauge_weight.md).
Write $d\mu_B=g_B\,dU$. Center changes of link lifts transport
corrected faces together with the background and any fundamental
spectator. They give no general equality of the 64 flux integrals.
Flat holonomies and external fluxes are different data.

There is one Majorana on $12N^4$ complex slots in the ordered
site-spin-color basis,
$D=(1+\Gamma\,\mathrm{sign}H_W)/2$, $C=\mathrm{spinJ}^{-1}\Gamma$,
$D_m=D+m(1-D)$, exponent $+\lambda^T CD_m\lambda/2$ and
$\operatorname{Pf}C=1$. The mass indeterminate tracks coefficients
only. All low budgets use $m=0$. Keep the actual
[F (14),(16),(20)–(21)](../../overlap_d11_nonexact_center_flux_20261226/sources.md)
tags $v(x)=a^2 f(ax)\otimes h_{I,p}(x)$ with unit compact $C^1$
profiles, corrected four-leaf planes, $Y=F/g$, $g=2/\sqrt\beta$,
and row polar $(YY^T)^{-1/2}Y$ set to zero at rank loss.
$\nu_Y$ counts occurrences of $Y$ in the tested product.
Stack raw rows as $V_e,V_o$ and put $A_e=a^{-1/2}V_e$.
Use left odd sources in equation-first order with $A_eD_m\lambda$,
$\sqrt a V_o\lambda$ and the multiplier
$\exp(-\xi^T A_e D_m C^{-1} A_e^T\xi/2)$.
Mixed contractions are $M=V_e C^{-1}V_o^T$.
The balanced left-source minor is $(-1)^{k(k-1)/2}\det M$
times the Pfaffian. Take the odd balanced mass coefficient after
moving the equations and subtraction too. Each remaining ordinary
atom of $2t$ slots has factor $(-a)^t\det Q$ for the skew splitting
$CD=Q(\bigoplus_j\sigma_j J)Q^T$, multiplying the selected determinant
of $V_o\bar Q$ and **all** unselected heights. Grouping follows F.
Field order in total degree $b$ costs $(-1)^{b(b-1)/2}$.
The mixed minor stays inside the integral. No fieldwise divided
covariance is assigned at a vacuum zero.

For the physical analytic bounds use F's fixed compact tile lift
of side $n\asymp a^{-1}$ with positive margin, $d=aN$,
$\delta=\beta^{-1/60}$, and the original four-sign
[common fit](../../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md)
at depth $J$, period $d$, $a^{-1}=n_0 L_0^J$ and
$\beta=\beta_J-2\kappa_{\rm collar}$ from
[trajectory (8)](../../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md).
Take fixed sufficiently large $d$ first or the specific D02.1
[all-onset selection](../../overlap_adjoint_20261205/overlap_spin_limits_dec25.md)
lines 237–260 and 272–279 under its hypotheses.
M/Tail §2 details why $d^4=O(\beta)$ there and
$(N/n)^4(1+\log\beta)^{33}\beta^{-3/2}=o(\delta^4)$.
There is no external refit or sea mass. The logarithmic slope
alone does not imply this delay. The fast cubes are outside the
physical tile estimates here.

The exceptional error uses $Z=Z_{0,0}$ at the common cutoff and
coupling. To absorb $e^{-c n^4\delta^4} Z$ into sector units use
$z_h>0$ and $\log_+(Z/z_h)=o(n^4\delta^4)$, M (S12). The untwisted
case has $z_0=Z>0$. Other even labels require their own positivity
where division occurs and their own comparison for the error.
No odd positivity or lower rate is assumed in any undivided result.
In particular $z_1$ denotes the first coefficient in an odd label,
whose massless vacuum is zero. No pressure lower theorem, uniform
spectral moment, continuum reconstruction, RG estimate or result
about the full source hierarchy is supplied here.

## Formal status

The fresh [replay](replay.txt) built 74 modules on the pinned Lean
4.32 YM graph, with 49 new theorem declarations. See [Build](Build.md)
for dependencies, command, proof interfaces and the limits of the
audit. The Wilson hard-band estimate, ordered-list and physical
arguments, trace criterion and opening estimates are paper proofs.
In particular §3 of Budget distinguishes grouped F variation from
M's sum before grouping. The restricted estimate would lose a
factor $1/c$ on a single height-$c$ block without grouping.
