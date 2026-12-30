# How much of the smallest line can a small exceptional array carry?

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· independent local supplier to [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· `overlap-formal-center-sector-20261230` · D11/A09 · `adjoint_overlap`
· Renko6626, human operator · OpenAI Codex · 30 December 2026.
The maintainer retains [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
Original parent `2132234d97c878a75827fbc268fe8642d228f42d`.

A small array can be tested directly under the **single-Majorana
deletion weights**. A thin plaquette target or an isolated hot
patch carrying substantial right-line mass can be absorbed into
the estimate for the remaining fields. This works down to a
single adaptive site with the spectral tests below. There is
also an absolute estimate on arrays with a measurable, sufficiently
strong local response. Neither estimate assumes a positive lower
bound on the vacuum.

[Tilt](Tilt.md) · [Applications](Applications.md) ·
[Localization](Localize.md) · [Response and restricted inverse](ResponseMass.md) ·
[Build, sources and reviews](Build.md) · [Pins](pins.json) ·
[Lean log](replay.txt) · [Exact checks](checks.txt)

## Target

This addresses the small-array gap after (P9) in
`actual_opening_complement_coverage/Payment.md` at
`cc1a98cb0bf3acd4e94a3350f78aa874ed9bbe9c`. The output is confined to
`n1/research/overlap_formal_center_sector_20261230/actual_opening_mode_weighted_arrays/`.
Work at $B=0$ and order the massless singular values $\sigma_i$
once per skew pair. Put
$$
 s=\sigma_1=\sigma_2,\qquad H_j=\prod_{i>j}\sigma_i,\qquad
 c_0=\operatorname{Pf}(CD)=s^2H_2,\qquad H_1=sH_2 .
$$
Use [F anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md)
and the pinned A09, spectral and first quartet inputs, including
their parity and real pairing results. Define
$$
 z_0=\int c_0\,d\mu_0,\quad
 \mathcal L_j(E)=w^j\int_{E\cap\{s\le w\}} H_j\,d\mu_0,\qquad
 B_2=\mathcal L_2(\text{all}).
$$
The goal here is to bound parts of $\mathcal L_j$ by $C z_0$
for $j=1,2$. On $s>w$ the budget is pointwise. Take either
$w=a$ or $w=a(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$ for fixed
physical side $d=aN>0$. All displayed comparisons are undivided.

## What the estimates give

On the low region with $g_0H_2>0$ and index zero, use the smallest
right quaternionic line $S$ of the positive-chirality restriction
to the Wilson-positive space. One line can be selected measurably
at a tie. Write $G$ for the remaining hard restriction. A mark
$e$ in Tilt is one positive link. Let
$a_e^2=\operatorname{Tr}(K_e^2 S)$ with $K_e$ a fixed exponential
about its endpoints, using $S$ also for the projection.
The local radius cost $R_e$ includes both one-sided localized
Hilbert–Schmidt norms of $G^{-1}$, $1+\sqrt\beta$ and when needed
a gauge collar cost. Write $F_e=\|\nabla_e\log g_0\|$ in unit
Lie angle. The constants below are uniform in $N,\beta,w$ in the
stated regimes. Tilt and ResponseMass (RM) number their M equations
separately.

1. **Small sets under the true integral.** Use inverse translations
   in a fixed link ball of radius $c_*/\sqrt\beta$. Suppose each
   link event occupies at most fraction $q$ of the inverse ball at
   every endpoint. On an event $E$, let the selected links satisfying
   these events have $\sum a_e^2\ge b>0$, $R_e\le L\sqrt\beta$,
   $F_e\ge H\sqrt\beta$ and competition cost $D_e^*\le M$ of
   Tilt (M6). Then Tilt (M12) gives
   $$
    \mathcal L_1(E)\le\mathcal L_2(E)
       \le \alpha(z_0+B_2),\qquad
    \alpha=C L^3 q(1+M)b^{-5/2}e^{-c\sqrt b H/L}.
   $$
   There is no volume or number-of-marks factor. No derivative
   of the soft line is required. The proof transports its local
   mass into a band even if the new operator is singular. It
   counts all ties, a low window through zero and factor-of-two
   widenings of both ends of every positive window. Filtering by
   the full endpoint cumulative mass and integrating back pays
   the search over links.
2. **Examples.** Applications sections 1–2 give $q\le C A\xi$ for
   agreement of a cold plaquette deficit with an exterior
   prediction to $\xi/\beta$ on chord $\le A/\sqrt\beta$.
   They give $q\le C A\xi^2/b_0^2$ for near-commutation with a
   second loop of chord at least $b_0/\sqrt\beta$ in the stated
   range. For bounded hot cubes surrounded by cold faces (A1)
   forces a large gradient. Here (A2) works with $q=1$.
   Small fixed tolerances or large fixed hot thresholds allow
   absorption at fixed spectral costs. Formula (A3) gives a
   second test using common left and right mass, including the
   zero endpoint.
3. **A local competition estimate.** For a prescribed or stable
   array, (A5)–(A8) replace $M$ by a single clipped trace of the
   hard spectrum weighted on the upper mask, with no logarithmic
   loss. Suppose neighborhoods of radius $c_A\beta^{1/4}$ about
   all upper-mask marks have chords at most $A/\sqrt\beta$.
   Localize (LZ10) bounds right mass by a constant times the
   maximum occupancy in such a ball divided by $\beta$. At the
   first possible concentration size, $O(\beta)$ upper-mask
   weight, (A8) bounds the competition cost uniformly, even with
   arbitrarily small hard heights. For the radius condition only
   the inverse tails below $\beta^{-1}$ still need testing.
   Cold incident faces at a single link are insufficient for
   this neighborhood estimate.
4. **Direct payment.** RM (M5) gives a different conclusion for
   fixed or stable arrays. Its $J_1$ sums absolute compressed
   first responses. Its cost $R_I$ uses the hard inverse
   **between** observed regions. On $J_1^2\ge c w R_I$ the
   two deletions each cost at most $C_c z_0$, independently of
   $B_2$. For instance Localize (LZ13)–(LZ14) suffice on a fixed
   array of $O(\beta)$ marks in the cold neighborhoods above,
   with summed response bounded below and smallest hard height
   at least $c w$. The localized criterion permits smaller
   heights. The response hypothesis is substantive.

## Physical conventions

The [common fit](../../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md#L49-L78)
and [trajectory](../../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md#L117-L145)
use $a^{-1}=n_0L_0^J$, $N=32\cdot3^i$ and
$\beta=\beta_J-2\kappa_{\rm collar}\asymp\log N$ at the selected
depth and period, with their own onset assumptions. Use periodic
fundamental $SU(2)$ links, the real adjoint, equal even sides and
four antiperiodic fermionic seams, at zero vacuum angle.
The original
[corrected weight](../../overlap_adjoint_20261205/gauge_weight.md)
is $d\mu_B=g_B\,dU$ for product probability Haar $dU$, with
$g_B=\prod_f W_\beta((-1)^{B_f}U_f)$ and
$W_\beta(X)=e^{\beta\operatorname{Tr}X/2}\int f(Y)f(X^{-1}Y)dY$
using the radius $1/240$ bump. A link center change transports
representatives and spectators. It gives no identification
between inequivalent fluxes.

Use $D=(1+\Gamma\operatorname{sign}H_W)/2$,
$D_m=D+m(1-D)$, $C=\mathrm{spinJ}^{-1}\Gamma$,
$\operatorname{Pf}C=1$, increasing site, spin, color order,
positive Berezin exponent $+\lambda^T CD_m\lambda/2$ and one
Majorana. There is no sea mass. These scalar budgets concern
part of [F (16),(20)–(21)](../../overlap_d11_nonexact_center_flux_20261226/sources.md#L176-L220).
Keep $a^2$ profiles with $Y=F/g$, $g=2/\sqrt\beta$, or the
prescribed polar frame with its rank-loss convention. Keep
left odd sources, equation rows $A_eD_m$ with $A_e=a^{-1/2}V_e$,
ordinary rows $\sqrt a V_o$, subtraction by
$\exp(-\xi^T A_eD_m C^{-1} A_e^T\xi/2)$ and the mixed minors
of $V_e C^{-1}V_o^T$ inside the same gauge integral. The
ordinary terms carry $(-a)^j\det Q_{\rm skew}$, the selected
determinant and all complementary factors. The scalar bounds
give no replacement for these signed, undivided saturations.

## Corrected residual and verification boundary

For the union of events tested by Tilt or Applications, take
the sum of their coefficients $\alpha\le1-\delta$ with fixed
$\delta>0$. With $R$ the full second deletion outside this union,
$$
       (1-\alpha)B_2\le R+\alpha z_0,\qquad
       \mathcal L_1(\text{all})^2\le z_0 B_2.
$$
Parts paid directly by RM, the earlier comparisons and O (O8)
on any region satisfying P (P9) can be bounded separately in $R$.
Thus the tilted estimate can remove a class of concentrations
even though the endpoint density retains the full deletion.
Replacing it by the vacuum fails at a singular endpoint.

**The remaining $R\le C z_0$ estimate is open.** In particular
one still needs actual weighted control of small hard heights
seen by the marks, unstable adaptive arrays with expensive
competing modes, wide hot regions with small force, spread
modes and weak or vanishing compressed responses. Nonminimal
index contributions, in particular $|\nu|=4$ for $H_2$, remain
in the residual. A concrete next step is to test the two
sub-$\beta^{-1}$ inverse sums at the end of Applications against
the actual $H_2$ weight on the active cold cells. This packet
does not infer (O9), a typical-field assertion, an odd denominator,
a continuum estimate or a milestone grade.

[ArrayFrame](ArrayFrame.lean) and [ArrayTilt](ArrayTilt.lean)
compile with the original staged YM imports. Their 42 new Lean
theorems include a covariant array bound, the continuous Haar
transport of a sum of weights, and coefficient comparisons under
explicit hypotheses. The stronger localization, endpoint
spectral and response estimates are paper proofs. The replay
log and [Build](Build.md) delimit each claim and list the pinned
sources, audits, tests and independent AI reviews. See
`RECEIPT.json` in the enclosing ZIP for the exact local commit
and trees. The branch has no shared or public changes.
