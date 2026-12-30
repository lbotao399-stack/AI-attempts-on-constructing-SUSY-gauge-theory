# The first mass coefficient in all 28 odd flux sectors

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· D11 [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· Renko6626 · OpenAI Codex · 30 December 2026 UTC
· input `2132234d97c878a75827fbc268fe8642d228f42d`.

The empty pairing vanishes everywhere on the odd support. A usable
positive test instead takes the trace of **one centered pair** on
the unmarked ket. At the microscopic level this is exactly
$[m]Z_{B,m}$. At a coarser level it measures how much of the zero
line remains after averaging. Its contraction gives the direction
of comparison needed for a lower bound.

* **Finite obstruction.** For equal sides $n$ the corrected face
  chords satisfy $\sum_p r_p\ge2n^2$. At threshold
  $n^2\tau<2/3$ at least $n^2$ faces fail. In particular the
  small all-good regions used in A and Resonant cannot supply the
  odd first-period lower bound at large delay. See [flags (19)–(20)](flags.md).
* **Finite comparison.** For any real spin-blind centered history
  $R$ the new test gives $c_1\|Ru\|^2$ for the unit zero vector
  $u$ on a minimal quaternionic line. It gives zero on extra
  zero lines. The smooth history loses a factor at least $L$
  in squared norm per step before the A wave is applied.
  See [cofactor (1)–(5)](cofactor.md). There is no lower
  bound here on $\|Ru\|$ for an actual minimal line.
* **Reference estimate.** [Bands (6)–(9)](bands.md) extends the
  smooth charged F reference to arbitrary accumulated width.
  For sufficiently large $n$ there is exactly one chiral zero
  pair with next singular value $\ge c/n$ in the indicated balls, including the real
  stationary graph. Both rows and columns of the remaining
  graph are bounded in Euclidean norm at a site. This is a
  mathematical argument using the source band estimates and the
  F smooth-bundle input.
* **Conditional normalization.** At a fixed intermediate resolution
  of order $\tau_0^{-1/2}$ for first periods, the regular log
  becomes small while the reference balls now fit. Test the
  perturbed ket with a single adapted pair, then use its order
  comparison with the fixed trace. Under the unmarked hypotheses
  below, [normalization (14)](normalization.md) gives a compensated
  coarse lower bound $e^{-A_0 V_0}$ for **every** real $|z|\le1/8$
  at the first periods. Equations (16)–(18) propagate a maximum
  and then give $e^{-u_0^A}z_1\ge L^{J-o(J)}$ at each fixed
  physical side for almost every one common target $0<t<1/8$.
* **Conditional marked consequence.** Under the additional individual
  estimates below, [marked (21)–(26)](marked.md) tests the necessary
  exponent one of the linear pair transfer, and gives the R8
  estimate for the centered dictionary defined below. The final
  pairing consumes at least two powers of the active radius.
  This argument works for all degrees with side- and target-dependent
  onset. The empty coefficient in this dictionary is zero.
  Summing the site and color pair gives $I_{+,0,1}+I_{-,0,1}=1$.

The [receipt](receipt.md) separates Lean, exact tests and analytic
arguments. [pins.json](pins.json) records exact inputs and file blobs.

## Physical data

Use periodic $SU(2)$ links with real adjoint hops, four fermion
antiperiodic seams, equal even sides $N$, $\theta=0$, a closed
binary face array $B$ and periods $b_{\mu\nu}$. Here
$h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2=1$,
equivalently binary rank four. Zero flux and all 35 nonzero
rank-two classes, including the seven resonant ones, are excluded.
Use the A/gauge_weight bump $f$ of radius $1/240$,
probability Haar per link and unnormalized fundamental trace,
$$
 d\mu_B=\prod_e dU_e\prod_p W_\beta((-1)^{B_p}U_p),\qquad
 W_\beta(U)=e^{\beta\operatorname{Tr}U/2}
             \int f(V)f(U^{-1}V)\,dV .
$$
The chord is $r_p=\|1-(-1)^{B_p}U_p\|$. The central lift in
[charts](charts.md) implements the corrected faces. Only cohomologous
representatives can be related by link signs. These leave adjoint
holonomy unchanged and provide no equality of inequivalent flux weights.

With height-one Hermitian Wilson kernel $H$, chirality $\Gamma$,
$P_\pm=(1\pm\Gamma)/2$ and $C=J_{\rm spin}^{-1}\Gamma$, use
$$
 D=(1+\Gamma\,{\rm sign}H)/2,\qquad D_m=D+m(1-D),\qquad
 c_j=[m^j]\operatorname{Pf}(C D_m),\qquad z_1=\int c_1\,d\mu_B .
$$
Use a positive Berezin exponent in increasing site, spin, real-color
order, $\operatorname{Pf}C=1$ and a **single Majorana**.
The parameter $m$ only extracts a coefficient. For chiral kernel
dimensions $2s_\pm$, A09 with the F/anchors four-seam transfer
on the corrected support gives index $2\bmod4$. Thus $s_++s_-$
is odd. $c_1$ is positive at nullity two and zero at larger
nullity, including accidental extra pairs at minimal index.
We use the positivity of $z_1$ for sufficiently fine lattices
from F/anchors §2 with its admissibility and smooth-kernel inputs.
All higher words keep their undivided values on all strata.
There is no sea mass or new sector coupling.

## Hypotheses for the transfer

Write $d=3^i=aN$ with $i\ge0$, $L=3^{k_0}$, $n_0=32\cdot3^{j_0}$,
$a^{-1}=n_0L^J$, $n_s=n_0 d L^s$ and $V_s=n_s^4$.
Use the same A fit and subtractions as A/overlap_ap_target_dec25,
$\beta=\beta_J^A-2\kappa_{\rm collar}$,
$x_s=x+11s\log L/(3\pi^2)$,
$\tau_s=\exp((\log\log x_s)^2)/\sqrt{x_s}$,
$w_s=\tau_s/\sqrt{x_{s+1}}$ and displacement
$x z/[8(1+\log x)^{30}]$. Choose reserves, then large $L$ and
letter weight $h_*$, then delay $x$ sufficiently large with
$n_0\asymp_L(\log x)^2$ as specified in charts. These are margins
on the original construction. A fixed numerical fit is covered
only if it meets them.

1. For (5) require the real auxiliary channels normalized over
   next output and tags given each finer history, the undivided
   pushforward at held output and the centered substitution of
   A/occupied_readings.
   The trace at level $s$ is $T_s$. Only $T_J$ is the denominator.
2. For (14) require also the uniform band and stationary estimates
   in bands, the unmarked input contract in charts and
   the real held density (12) with the actual scalar compensation
   and the full regular log bounded in absolute labelled norm.
   Keep winding labels, original ordered repair groups, fixed
   guards and both A kinetic tests. The stop
   $s_*=\min\{s:n_0L^s\ge4\tau_0^{-1/2}\}$ is independent of
   side, depth and displacement. Require $J\ge s_*+1$.
3. For (18) use in addition the absolute holomorphic estimate (15)
   through that stop, the A real matching and scalar comparison
   of division_periods, wave bounds and compatible shifted histories.
   [Charts](charts.md) details the extension from Winding/README
   107–157 through Winding/comparison 421. It uses W/transfer H0,
   N §§7–16,118–120 and A estimates on the actual lifted arguments
   **before** branch summation, including held-variable extensions.
   A flat inverse of the physical plus projection is unavailable.
4. For (21)–(26) also require Marked/README 136–184 on those
   charts, including protected response paths, likelihood, seed,
   contraction and comparison estimates, analytic wave variation,
   raw birth bounds and both distance moments $CL^{-3/2}$ on
   open rows even at raw ends. The final section of charts
   spells out these extra requirements. An estimate on the
   assembled neutral ket alone would be insufficient.

## Centered physical words in (24)–(26)

Use paired wedges $\Omega_+,\Psi$ for $P_+$ and
$(1+{\rm sign}H)/2$ in frames $(u,-J_{\rm spin}\bar u)$.
Take $X=P_+J_{\rm spin}a^\dagger_{\rm op}+P_-a_{\rm op}$
with $X_i\Omega_+=0$ as corrected in
A/overlap_occupied_words_erratum_dec28. Keep left odd sources.
Center after extracting $\exp(\eta^TC^{-1}\eta/2)$. Keep the
equation stack $F_e D_m$ with rows $a^{-1/2}v_i^TD_m$ before
the ordinary $\sqrt a\,v_j^T$, its prescribed subtraction
$\exp(-\xi^T F_eD_mC^{-1}F_e^T\xi/2)$ and mixed contact
$v_i^TC^{-1}v_j$ of F/sources. The estimate here is on the
centered comparison words only.

Use $n_\sigma$ rows $f_j$ of a single chirality $\sigma$ before
ordinary dilation from F/sources 3–30,44–53,91–105. Use $a^2$
per site, unit compact $C^1$ profiles, common lifted tile with
positive physical margin and columns of corrected
$Y=F_{\rm clover}/g_{\rm bare}$ or $(YY^T)^{-1/2}Y$ with zero
value at row rank loss, $T_i=-i\sigma_i/2$,
$g_{\rm bare}=2/\sqrt\beta$. With (1) put
$$
 I_{\sigma,k,q}=z_1^{-1}\int \sum_{|S|=k}
 \left\langle\Omega_+,\prod_{j\in S}L_\sigma(f_j)
         \frac{M_{-\sigma}^q}{q!}\Psi\right\rangle d\mu_B .
$$
Moving $2k$ labels left and restoring the pair signs carries
$(-1)^k\sigma^k$. By W/moments (W1)–(W2) each complete subset
is nonnegative and vanishes unless $k-s_\sigma=q-s_{-\sigma}\ge0$.
Thus $k+q$ is odd for a nonzero term. No stratum with $c_1=0$
is discarded in this formula.

## Source interfaces

In the [pinned research directory](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research)
A is `overlap_adjoint_20261205` and F is
`overlap_d11_nonexact_center_flux_20261226`.
Occupied and division stems refer to A/overlap_occupied_*_dec24.md
and A/overlap_division_*_dec24.md. A/repair abbreviates occupied_repair.
N denotes the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf).

| Local packet | Lane | Commit |
|---|---|---|
| Flat | flat | dc826d337b9e1a0dc629781bca8b97726e313f1f |
| Topology | topology | 1a4b55e16dc84712c5e73b01a8dd53ef4490d13d |
| W | positive_words | 8c24cb1ead6a933d3448a19077527f4b9e2f6d6b |
| Winding | winding_transfer | 69726084461e7ce1fa38c0c6e475b362da7019bc |
| Marked | marked_multiscale | 7175e2add2a23d7fd25c0d755cf52521fce5291a |
| Resonant | resonant_reference | 1832ef3d89f4c1c3a53a1c5d8dcdbd9709096aa1 |

For the [frozen port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal/overlay/YM/CF/Matter)
use YM.CF.SU.matter via Rep.lean (Slot, each, triple) and Pair.lean
(Pair.pairing, Pair.fullM) with the oriented adjoint and source
basis change of Flat/bridge 98–114. In the [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF)
the interfaces are Lat.seam, hop, shift, frame, band in
Lattice/Frame.lean, WilsonFrame.H0, H, gap, bounded in Operator/Gap.lean,
Safe.polar_square, Safe.polar_star, polarity_scalar,
WilsonFrame.overlap and gw in Lattice/Overlap.lean, coupl,
pairTerm, pairWave and pf in Fock/Pairs.lean and Fock/Laplace.lean.
The normalized wick in BPress/Pf/Wick.lean requires a nonzero
pairing. It cannot implement the trace (1) by vacuum division.

Remaining work includes verifying the named analytic inputs on
every required branch of an actual implementation, arbitrary fixed
targets at later periods, simultaneous growing volumes, balanced
mass derivatives with all equation and subtraction terms, and
analytic formalization. Nothing here bounds the probability
of extra index, proves an actual-field uniform gap, fixes relative
sector weights, or makes a continuum, mass-gap or score claim.
