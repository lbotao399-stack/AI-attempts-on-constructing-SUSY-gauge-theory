# A reference for the seven resonant twists of the adjoint half-overlap

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· independent local supplier for [D11 #907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· 30 December 2026 UTC · Renko6626 · OpenAI Codex

Input **2132234d97c878a75827fbc268fe8642d228f42d**.
The empty Majorana overlap at the projectively flat reference
vanishes in these classes. Replacing the missing plus pair by a minus
pair leaves one complex two-by-two Schur block. Its first variation
vanishes on the four link variations below. The leading nonzero
determinant signal is quartic and can be separated from local
corrections by a mixed fourth difference.

* **Finite operator result.** On every side $n$ divisible by 32,
  for four separated transverse tents of mean $\mu=1/32$, the
  coefficient of $t_1t_2t_3t_4$ in the bare, undivided Majorana
  overlap divided by the fixed free frame scalar $A_*$ is exactly
  $n^2\mu^4$ for one-axis cuts. For two-axis cuts it is at least
  $(361/800)n^2\mu^4$ and its ratio to $n^2\mu^4$ tends to $1/2$
  with exponential error. See [bare §3](bare.md).
* **Conditional unmarked result.** Equation (9) in [block](block.md)
  gives the signal uniformly in the accumulated width. At a single
  intermediate level, (15) in [difference](difference.md) survives
  the regular log without assuming its four-letter coefficient
  vanishes. On the all-on sequence of block §5 a direct
  physical graph has inverse projection norm of order
  $1/(n\delta^2)$ and at least one conjugated projected creation
  column costs $\gtrsim1/(n^3\delta^2)$.
  Under the unmarked assumptions below this gives (16), a lower
  bound $\exp(-A_0 V_0)$ on the original compensated integral at
  every first period and all sufficiently late depths on the real
  displacement interval $|z|\le1/8$. [Transfer](transfer.md) gives (19), the
  **maximum** lower bound $\exp(-A_1 V_0)$ on the interval for all
  periods, and (20), an eventual polynomial-in-depth lower bound
  at each fixed side for almost every common target $0<t<1/8$. The
  constants $A_0,A_1$ are independent of side, class and depth
  for a fixed eligible fit. They can grow rapidly with the delay.
* **Conditional marked result.** With the additional marked-step
  inputs below, (21) extends the positive-word (R8) bound of the
  earlier nonresonant calculation to these seven, at those same
  generic targets with side- and target-dependent onset. The polynomial is
  independent of the side. There is no positive sea mass, chemical
  potential or sector-specific adjustment to the target.

The analytic statements are mathematical arguments. [Receipt](receipt.md)
describes the finite Lean theorems, exact checks, independent AI
reviews, offline replay and proof boundaries. [Pins](pins.json)
records the commits, trees, paths and blobs.

## Physical data and sector

At $\theta=0$ use periodic $SU(2)$ links, equal even sides $N$,
the full real adjoint and four AP spin seams. Use the closed binary
face field $B$, periods $b_{\mu\nu}$ and
$h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod2$ from F/anchors.
With probability Haar per link, unnormalized fundamental trace and
the radius-$1/240$ bump from A/gauge_weight, keep
$$
 d\mu_B=\prod_e dU_e\prod_p W_\beta((-1)^{B_p}U_p),\qquad
 W_\beta(U)=e^{\beta\operatorname{Tr}U/2}
                   \int f(V')f(U^{-1}V')\,dV'.
$$
A sign change on links pulls the whole observable back under a
change by a coboundary. It leaves adjoint hops fixed. It cannot
move an adjoint holonomy, or justify equal weights for inequivalent
fluxes.

Let $H$ be the height-one Hermitian Wilson kernel, $\Gamma$
chirality, $C=J_{\rm spin}^{-1}\Gamma$. In increasing site, spin,
real-color order with positive Berezin exponent and
$\operatorname{Pf} C=1$ use
$$
 D=(1+\Gamma\,\mathrm{sign}H)/2,\quad D_m=D+m(1-D),\quad
 c_j=[m^j]\operatorname{Pf}(CD_m),\qquad z_h=\int c_h\,d\mu_B .
$$
Here $m$ is a formal coefficient variable. In block and bare the
local symbol $m$ instead counts axes in a cut. A09 with the F/anchors
four-sign transfer gives chiral index $2h\bmod4$ on the corrected
support. For chiral kernel dimensions $2s_\pm$, one has
$s_++s_-\equiv h\bmod2$ and $c_h=0$ when $s_++s_->h$. Use one
Majorana, $z_h>0$ after the F onset and original **undivided**
insertions on all strata before division by this integrated number.

The seven classes are $b_{\mu\nu}=v_\mu+v_\nu\bmod2$ for nonconstant
binary $v$ identified with its complement. Four cuts have a smaller
part of size one, three have both parts of size two. They have rank
two, $h=0$, and one periodic fermion color in their flat mesh.
We use outgoing double wraps, as in F/independent_volume/anchors,
Flat/deformation and Topology/FlatAnchor. The previous nonflat
witness and fixed-side expansion do not bound the regular log
relative to the lifted determinant at arbitrarily many iterations.
The other classes consist of 28 nontrivial rank-two twists with
no periodic color, zero flux, and 28 rank-four twists with $h=1$.
In particular no argument here eliminates the obligatory odd-sector
kernel lines.

## Trajectory and exact hypotheses

Write $d=3^i=aN$, $i\ge0$, $L=3^{k_0}$, $n_0=32\cdot3^{j_0}$,
$a^{-1}=n_0 L^J$, $n_s=n_0dL^s$, $V_s=n_s^4$. Use the A fit of
A/overlap_ap_target_dec25 §1 and the four-sign hierarchy with the
original $\beta=\beta_J^A-2\kappa_{\rm collar}\asymp J$.
Let $x_s=x+s\ell$, $\ell=11\log L/(3\pi^2)$,
$b_s=\lceil(\log x_s)^2\rceil$,
$\tau(y)=\exp((\log\log y)^2)/\sqrt y$, $w_s=\tau(x_s)/\sqrt{x_{s+1}}$.
The coordinate $z$ is the common displacement in units
$R_x=x/[8(1+\log x)^{30}]$. All choices of tests, stationary
histories, thresholds, compatible columns, masks, ordered repair
frames and nets are made before displacement. Take fixed support
reserves, then sufficiently large $L$, letter weight $h_*$, delay
$x$ and eligible $C_L b_0\le n_0\le3C_L b_0$ as in Winding/README.
This includes the margin in (12), winding buffers and all
sufficiently-large-$x$ requirements in (10)–(16). A previously
specified numerical tuple is covered only if it meets these tests.
There is no new bare fit at the intermediate level.

The following states the required analytic inputs separately so the
new lemma can also be used directly.

1. For **(9)** use the actual A/occupied_bands symbols and lifted
   path construction, and A/occupied_stationary with its uniform
   exponential path and curvature bounds, spin reality and small
   collar as detailed in block §2. Keep the history and all long
   rows. For the bare coefficient (17) only the physical Wilson
   operator, its positive sign projection and the paired occupied
   identity are needed.
2. For **(16)** use the exact unmarked coarse density at the
   level in (10), with its original normalized real gauge channels
   and fixed-link pair preservation. After integrating tags the
   marginal must be nonnegative and integrate to $z_0$. On the
   weak configurations of (10), the output has no flags, trivial
   exceptional packing and tag-independent regular entries, as
   in A/occupied_startup §1 and components 38–72. Require the
   all-good expression in difference §3 with the original scalar
   bounds there, and (13) with fixed recorded supports containing
   all link and predicate reads. An aggregate estimate after
   cancellation between supports would be insufficient. Use the
   original slot evaluation and arbitrary-word ket identity.
   No lower bound on a physical pairing is an input.
3. For **(19)–(20)** use also the absolute holomorphic estimate
   (18), the A/division_periods real matching and scalar comparison,
   with the same compensation $u_0^A$ across the sectors at each
   $(i,J,z)$. Transfer §1 checks the mesh extension of the unmarked
   construction through (18) conditional on Winding/README 107–157,
   including the original A fixed point, N §§7–16,118–120 and A
   component estimates **before summation**, cover and derivative
   reserves, the single ordered lift on each repair group,
   zero-padded actual records, the precise common A subtractions,
   wave parameters and step domains. The flat physical plus-map
   inverse used in Winding/comparison 423–447 is excluded.
4. For **(21)** use in addition the individual branch and open-end
   estimates of Marked/README 136–184. They include the original
   guarded gauge interpolations, likelihood and seed bounds, lifted
   rows with two distance moments $CL^{-3/2}$ also at raw ends,
   summed contraction bounds, analytic wave disk, comparison
   simplex estimates and rectangular ket identity. Keep charge,
   ordered physical slots and the original tests. None of these
   ingredients follows from a bound on neutral arrays alone.

## Physical coefficient used in (21)

Use paired wedges $\Omega_+,\Psi$ for $P_+=(1+\Gamma)/2$ and
$\Pi=(1+\mathrm{sign}H)/2$ with pairs $(u,-J_{\rm spin}\bar u)$.
With $P_-=1-P_+$ use the corrected
$X=P_+J_{\rm spin}a^\dagger_{\rm op}+P_-a_{\rm op}$ from
A/overlap_occupied_words_erratum_dec28. Here $X$ is the field
column, distinct from the free graph in block. Put odd sources on
the left. Center after extracting $\exp(\eta^TC^{-1}\eta/2)$.
Keep the equation rows $a^{-1/2}v_i^TD_m$ before the ordinary
rows $\sqrt a\,v_j^T$, their prescribed subtraction
$\exp(-\xi^TF_eD_mC^{-1}F_e^T\xi/2)$ with $F_e$ the equation
stack before $D_m$, and mixed contact $v_i^TC^{-1}v_j$ of
F/sources. Equation (21) concerns only the centered comparison words.

Use the $n_\sigma$ physical rows $f_j$ of chirality $\sigma=\pm1$
before ordinary dilation, from F/sources 3–30,44–53,91–105. Each
uses $a^2$ per site, a unit compact $C^1$ profile on the common
tile lift with positive physical margin, and a column of the
corrected four-leaf $Y=F_{\rm clover}/g_{\rm bare}$ or
$(YY^T)^{-1/2}Y$ set to zero at row rank loss. Take
$T_i=-i\sigma_i/2$, $g_{\rm bare}=2/\sqrt\beta$.
For $\tau=-\sigma$ and the first spin $e_{v,c,\tau}$ of a Weyl pair,
$$
 L_\sigma(f)=\sigma(fX)(\bar f J_{\rm spin} X),\quad
 M_\tau=\sum_{v,c}L_\tau(e_{v,c,\tau}),\quad
 I_{\sigma,k,q}=\frac1{z_0}\int\sum_{|S|=k}
  \left\langle\Omega_+,\prod_{j\in S}L_\sigma(f_j)
       \frac{M_\tau^q}{q!}\Psi\right\rangle d\mu_B .
$$
The ordered odd coefficient carries $(-1)^k\sigma^k$ in moving
the $2k$ labels to the left and restoring the pair signs.
By W/moments (W2) each complete subset is nonnegative and
vanishes unless $k-s_\sigma=q-s_\tau\ge0$. This includes
insertions which can be nonzero even when $c_0=0$.

## Source interfaces and remaining work

In the [pinned research tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research)
A denotes **overlap_adjoint_20261205** and F denotes
**overlap_d11_nonexact_center_flux_20261226**. Occupied and division
stems refer to A/overlap_occupied_*_dec24.md and
A/overlap_division_*_dec24.md. Short references such as A/reset
are to occupied_reset. N is the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf).
Sibling names refer to these exact local commits.

| Name | Lane | Commit |
|---|---|---|
| Flat | flat | dc826d337b9e1a0dc629781bca8b97726e313f1f |
| Topology | topology | 1a4b55e16dc84712c5e73b01a8dd53ef4490d13d |
| W | positive_words | 8c24cb1ead6a933d3448a19077527f4b9e2f6d6b |
| Winding | winding_transfer | 69726084461e7ce1fa38c0c6e475b362da7019bc |
| Marked | marked_multiscale | 7175e2add2a23d7fd25c0d755cf52521fce5291a |

For the [frozen port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal/overlay/YM/CF/Matter)
read YM.CF.SU.matter via Rep.lean (Slot, each, triple) and
Pair.lean (Pair.pairing, Pair.fullM) in a real orthonormal adjoint
frame. Flat/bridge 98–114 spells out the determinant-one basis
change and transport of pairing and sources. In the [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF)
the relevant interfaces are Lat.seam, hop, shift, frame, band in
Lattice/Frame.lean, WilsonFrame.H0, H, gap, bounded in Operator/Gap.lean,
Safe.polar_square, Safe.polar_star, polarity_scalar,
WilsonFrame.overlap and gw in Lattice/Overlap.lean. See also coupl,
pairTerm, pairWave and pf in Fock/Pairs.lean and Fock/Laplace.lean.
BPress/Pf/Wick.lean's normalized wick needs a nonzero pairing. Its
division is unavailable here. No external integral theorem is
ascribed to the donor or port.

Still open are verification of the analytic inputs for an actual
implementation, lower control for an arbitrary prescribed common
target at all large periods, arbitrary simultaneous limits,
odd-sector transport and full analytic formalization. There is
no uniform physical $D$ gap assumption for actual fields, relative-sector
weight conclusion, continuum, mass gap or score claim.
