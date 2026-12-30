# The first low pair beyond the near-flat set

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· independent local supplier to [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· `overlap-formal-center-sector-20261230` · D11/A09 · `adjoint_overlap`
· Renko6626, human operator · OpenAI Codex · 30 December 2026.
The maintainer retains [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
Original parent `2132234d97c878a75827fbc268fe8642d228f42d`.

**Two opposite collective shifts pay both deleted products on a
curved set where bounded local changes fail.** The comparison uses
the actual Majorana and gauge weights, and allows a singular
starting operator. There is also a broader estimate for repeated
or nearly commuting local curvature patterns. Global coverage
on the remaining untwisted law is open.

[Collective comparison](Collective.md) · [Curved obstruction](Rough.md)
· [Bloch calculation](Bloch.md) · [Local response test](Coercivity.md)
· [Integrated event estimate](Payment.md) · [Build and reviews](Build.md)
· [Pins](pins.json) · [Lean](replay.txt) · [Exact checks](checks.txt)

## Question and result

Set $B=0$ and order the singular values of the massless half-overlap
as $\sigma_i$, once per skew pair. Write $V=N^4$,
$H_j=\prod_{i>j}\sigma_i$, $s=\sigma_2$ and
$z_0=\int c_0\,d\mu_0$, with $c_0=\operatorname{Pf}(CD)$.
By [F anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md)
and the A09 and spectral inputs, $\sigma_1=s$,
$c_0=H_0=s^2H_2$ and $H_1=s H_2$, including zeros. We seek
$$
        \mathcal L_j(E)=w^j\int_{E,\ s\le w} H_j\,d\mu_0
                \ \le\ C z_0,\qquad j=1,2 .
$$
On $s>w$ the pointwise budget follows directly. Allow $w=a$
or $a(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$ at fixed
physical side $d=aN>0$. The earlier one-link supplier removes
fields with a positive fraction of faces of fundamental chord
$\le c_\eta/\sqrt\beta$ for sufficiently small $c_\eta$.
The following results concern the complement.

1. **Local obstruction.** Consider alternating links (B1) with
   size $A_0/\sqrt\beta$ and a common axial phase
   $(\pi+\beta^{-1/3})/N$. Every plaquette chord exceeds the
   earlier threshold and every site has three loops with
   a joint adjoint gap of order $1/\beta$ in squared norm.
   On a full-dimensional set of positive Haar and deleted
   weight the first four skew heights are all comparable to
   $\beta^{-1/3}/N$. Despite a positive summed first response
   and order $V$ active links, each fixed-menu local opening
   scale is at most $C/[V(1+\sqrt\beta)]$. Even arbitrary
   supported endpoints changing $o(\log\beta)$ links have
   $g_0(E)c_0(E)=o(g_0(U)w^jH_j(U))$ uniformly there.
   See (R1)–(R12), (C10). The set is small in total weight,
   quantified in (K10). It cannot disprove averaged coverage.
2. **Collective opening.** Use a prescribed spanning-tree frame,
   right multiply every positive link by
   $\exp(\mp i\delta\sigma_3/(2N))$ and undo the frame change.
   These two Haar maps on all $4V$ links satisfy
   $$
      \sum_{\pm}g_0(E_\pm)c_0(E_\pm)\ge
                 e^{cN^2}g_0(U)H_j(U)
   $$
   throughout the larger neighborhood of radius $\kappa_1/N$
   per nontree link around (B1). Thus the integral there costs
   at most $2e^{-cN^2}z_0$ even before $w^j$. No pressure
   comparison is needed. The proof uses positive gauge log
   curvature in this particular direction, cancellation of the
   extensive term in a normalized hard log Hessian, and the full
   list of competing soft slots at the two endpoints. More
   generally (K2)–(K4) and the stated frame and collar hypotheses
   suffice. No sign or tail assumption from that criterion is
   made about unexamined fields.
3. **Payment for repeated patterns.** A fraction of repeated
   neighboring plaquette deficits to tolerance $\xi/\beta$, or
   a fraction of anomalously small commutators at that scale,
   costs at most $e^{-c m}z_0$ in $\mathcal L_j$ for sufficiently
   small fixed $\xi$ on the arrays in Payment §4. This works
   for $m\ge K V(1+\log\beta)^{33}\beta^{-3/2}$ selected sites,
   allowing specified families of arrays with at most exponential
   multiplicity in $m$. The estimate uses the pinned AP pressure
   input. The actual determinant is retained by a joint moment
   bound, never by assuming independent gauge and spectral laws.
4. **Local lower test.** (C2)–(C8) lower-bound the original
   opening score by $c F_*^2$, using the on-site color Gram
   matrices with explicit errors or a finite Wilson polynomial.
   A field with large summed derivative may still fail this test.
   It charges local hard inverse costs, concentration and
   competing spectral masses before giving an integrated bound.

## The remaining estimate

The exact sibling inputs are `actual_higher_saturation_budget/Opening.md`
(O) at `16d3c3388c4ee82517a573a7b65eded3f7df2d18`,
`first_quartet_integral` (Q) at
`4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf` and
`actual_one_link_opening_coverage` (T, L and Flat) at
`f307b2962259547cec44d6081b84733c9f452b2d`.
They are separate from this clean branch. On the minimal index
domain of O let $a_e^2$ be the squared local Hilbert–Schmidt mass
of the smallest right quaternionic line in the tall restriction,
$Q_e$ the rounded Schur-column response scale of the allowed
mark, $D_e$ the sum of competing hard band masses reaching
the relative threshold of O §4. O controls the integral with
score $\mathbf1_{\mathcal D}\sum_{D_e\le M,\ Q_e\ge L'w}a_e^2$.
The missing (P9) asks for a lower average of this score against
$H_j\,d\mu_0$ on the residual set after the removals above.
There is no proof here that such coverage persists for spread
modes with irregular local curvature. The two-image comparison
leaves open the sign of the gauge curvature, control of the
hard inverse tail and the endpoint low-list deficit outside its
tested classes. The event estimate leaves open mode-weighted
concentration on small exceptional arrays. No proof of global
(O9), (O2), normalized odd estimates, other flux laws, a uniform
source hierarchy, RG iteration or continuum limit is claimed.

## Physical conventions

The [common fit](../../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md#L49-L78)
and [trajectory](../../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md#L117-L145)
use $a^{-1}=n_0L_0^J$, $N=32\cdot3^i$ and
$\beta=\beta_J-2\kappa_{\rm collar}\asymp\log N$ at the selected
depth and period, with their own onset assumptions. Use periodic
fundamental $SU(2)$ links, the real adjoint, equal even sides and
four antiperiodic fermionic seams, at zero vacuum angle.
The parameter $\theta$ of (B1) detunes a link phase. It changes
neither a face flux nor a spin prescription. The original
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

## Verification boundary

[Checker.lean](Checker.lean) and [Payment.lean](Payment.lean)
prove the folded auxiliary Wilson block theorem, two-band
stability, finite reflection and moment implications and
conditional integrated comparison under actual YM imports.
The fresh supplier replay compiled 78 modules with 39 new
theorems. The analytic arguments, extraction of the physical
Bloch blocks, determinant estimates and physical verification of
the event tests are paper proofs. See [Build](Build.md) for
the source pins, exact commands and same-family independent
technical reviews. This lane changes no shared project files,
remote objects, grades or ownership.
