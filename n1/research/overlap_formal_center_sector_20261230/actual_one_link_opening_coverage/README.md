# One-link coverage and the untwisted low pair

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· local supplier to [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· `overlap-formal-center-sector-20261230` · D11/A09 · `adjoint_overlap`
· Renko6626, human operator · OpenAI Codex GPT-6.3-Astra
· 30 December 2026. The maintainer retains [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).

[Flat spectrum](Flat.md) · [Sparse endpoints](Local.md) ·
[Integrated estimates](Tube.md) · [Lean replay and review](Build.md)
· [Inputs](pins.json) · [Log](replay.txt) · [Exact tests](checks.txt)

## What is settled

**Local opening fails on an open part of the actual untwisted law.
The global average in (O9) remains open.** The failure occurs even
where the first deleted product is strictly positive. We compute
its size, give a collective opening for this part of the integral,
and remove a larger family of nearly flat fields from the proposed
lower estimate. We focus on the even label $B=0$.

Let **O** denote `actual_higher_saturation_budget/Opening.md` at
`16d3c3388c4ee82517a573a7b65eded3f7df2d18` and **Q** denote
`first_quartet_integral` at
`4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf`. For
$V=N^4$ write $\sigma_1\le\cdots\le\sigma_{6V}$ for the massless
singular values **once per skew pair**, $H_j=\prod_{i>j}\sigma_i$,
$c_j=[m^j]\operatorname{Pf}(CD_m)$ and $z_j=\int c_j\,d\mu_B$.
By the index parity and spectral factors in [D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md)
in the even class, $s=\sigma_1=\sigma_2$,
$H_0=c_0=s^2 H_2$ and $H_1=s H_2$. These are undivided identities
including exact zeros. The first low budget at scale $w$ is
$w\int_{s\le w}H_1\,d\mu_0$. We also keep the second.

For clarity, O selects a smallest right quaternionic line $S$ of the
restriction between Wilson-positive and chiral-positive spaces,
with corresponding left space $T$, including excess null directions.
On its minimal-index domain at $s<1/2$, $a_e,b_e$ are their local
Hilbert–Schmidt sizes under the exponential multiplier about mark $e$.
O (O3) uses a Schur-column Taylor test of achievable size $q_e$,
rounded down on a chosen grid to $Q_e$. Its cost $D_e$ in O §4 sums
the competing hard-band masses $Y_{f,\theta}$ at least
$c_* a_e^2/4$ across marks and grid scales. For $j=1,2$ at $h=0$
the proposed input was
$$
 \int_{s\le w} H_j B_{M,L'}(w)\,d\mu_0
 \ge \eta\frac{1+M}{(L')^2}\int_{s\le w}H_j\,d\mu_0,\qquad
 B_{M,L'}(w)=\mathbf1_{\mathcal D}
       \sum_{e:D_e\le M,\ Q_e\ge L'w} a_e^2 ,
$$
for some fixed $\eta>0$, $M\ge0$, $L'\ge1$ and a fixed finite
derivative menu. O (O8) already pays the left side after scaling.
The right side is a deletion-weighted integral, so a statement
about prevalence under the empty Pfaffian alone would be insufficient.

* On a full-dimensional Haar chart $\Omega_R$ near four commuting
  cycle angles $\pi+\theta_\mu$, every $q_e\le C/[V(1+\sqrt\beta)]$,
  even at soft ties. The score is zero for the scales below, before
  charging any competing masses. There is no persistent kernel pair
  for this even label. The distinct odd test O (O12), which charges
  a surviving kernel line once, is outside this obstruction.
* The chart is in **zero external flux**, different from Q's seven
  projectively flat examples. Four AP seams and the charged colors
  produce four soft skew pairs, with the unselected hard product
  $H_4\asymp N^4p_{\rm AP}$. Here $p_{\rm AP}$ is the free
  identity-link value. This estimate persists under small
  perturbations in link $\ell^2$ norm. No independent spectator law
  enters the proof.
* For $u=Nw\to0$, $N^2w\to\infty$ and $j=1,2$,
  $$
     w^j\int_{\Omega_R,\ s\le w} H_j\,d\mu_0
        \asymp u^8\int_{\Omega_R}c_0\,d\mu_0>0 .
  $$
  This is (T10). Section 4 of Tube also gives a limiting constant
  in transverse Haar units. At larger $u$ use (T7). On deeper shells
  **every** direct endpoint changing a bounded number of links
  fails the scale-$w$ lower payment, even if selected adaptively
  (T8). In contrast one can use $O(u^{-4})$ disjoint shifted boxes
  from simultaneous changes of all wraps. These are nonlocal moves.
* At either radius in (T9), $w=N^{-1+o(1)}$, the missed tube
  contribution divided by $z_0$ is at most
  $\exp[-9V\log N+o(V\log N)]$ by an elementary estimate.
  The original AP pressure input sharpens its leading log to
  $-18V\log N$ in (T14). The tube gives no uniform lower fraction
  of the entire low deletion. The reduction (T12)–(T13) removes
  all configurations with a specified fraction of sufficiently small
  plaquettes from the needed lower estimate, independently of their
  holonomy. One still needs coverage or a different payment on the
  complement.

## Physical scope

Use periodic fundamental $SU(2)$ links, the real adjoint, four equal
even AP fermionic axes and one oriented Majorana in ordered site,
spin and color slots. At zero physical vacuum angle write
$d\mu_B=g_B\,dU$, with probability product Haar $dU$ and
$g_B=\prod_p W_\beta((-1)^{B_p}U_p)$ using the [original collar](../../overlap_adjoint_20261205/gauge_weight.md).
Here $W_\beta(X)=e^{\beta\operatorname{Tr}(X)/2}\int f(Y)f(X^{-1}Y)\,dY$,
$f(Y)=\exp[-1/(1-t)]$ for $t=240^2(2-\operatorname{Tr}Y)<1$,
and zero otherwise. The vector $\theta$ in the proofs is a holonomy
coordinate. A center change transports a face representative and
all fundamental spectators. No change equates different flux laws.

Take $D=(I+\Gamma\operatorname{sign}H_W)/2$,
$D_m=D+m(1-D)$, $C=\mathrm{spinJ}^{-1}\Gamma$, $\operatorname{Pf}C=1$
and exponent $+\lambda^T C D_m\lambda/2$. There is no sea mass.
The scalar budgets majorize parts of [F (16),(20)–(21)](../../overlap_d11_nonexact_center_flux_20261226/sources.md).
Keep its $a^2$ profiles with $Y=F/g$, $g=2/\sqrt\beta$, or its
row polar zero at rank loss. With left odd sources, equation rows
$A_e D_m$, $A_e=a^{-1/2}V_e$, ordinary rows $\sqrt a V_o$ and
the prescribed factor $\exp(-\xi^T A_e D_m C^{-1}A_e^T\xi/2)$,
the mixed minors of $V_e C^{-1}V_o^T$ stay inside the same integral.
Each ordinary $2j$-slot term carries $(-a)^j\det Q_{\rm skew}$,
the selected determinant and the unselected product, grouped at
equal heights. The scalar estimates are not identities with these
physical coefficients. No fieldwise quotient, source-order change,
odd-denominator positivity or positive sea regulator is used.

For the fitted family retain $a^{-1}=n_0 L_0^J$, $d=aN$,
$N=32\cdot3^i$ and the common untwisted fit
$\beta=\beta_J-2\kappa_{\rm collar}$ at its own depth and period,
with $\beta\asymp\log N$. See [common fit](../../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md)
49–78, [trajectory](../../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md)
117–145 and the earlier weighted moments `Tail.md` §2.
Use fixed physical side or the specific D02.1 all-onset sequence
in [spin limits](../../overlap_adjoint_20261205/overlap_spin_limits_dec25.md)
237–260, 272–279 under its source hypotheses. Both $w=a$ and
$w=a(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$ obey
$w=N^{-1+o(1)}$, $N^2w\to\infty$.
The second gives $u\to0$ at fixed side, also under the explicit
all-onset delay $d^4=O(\sqrt{\log\beta}/\log\log\beta)$ derived
there in Tail §2. At $w=a$, $u=d$ and (T7),(T9) apply, outside
(T10)–(T11)'s small-$u$ regime.

## Formal boundary

The actual operator response and the finite Haar payment principle
are checked in [Response](Response.lean) and [Coverage](Coverage.lean).
The full fresh supplier replay compiled 76 modules with 28 new
theorems. The Wilson stencil localization, free product asymptotics,
tree chart, sparse estimates and quantitative integrated comparisons
are paper arguments. See [Build](Build.md) for the precise interfaces
and same-family AI reviews. The global low-pair budget, other labels,
general physical hierarchy, normalized odd comparison, continuum
limit and RG iteration remain outside this result.
