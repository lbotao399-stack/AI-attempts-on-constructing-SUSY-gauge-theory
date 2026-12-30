# External marked estimates for the adjoint half-overlap

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· independent local supplier for D11 [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· 30 December 2026 UTC · Renko6626 · OpenAI Codex

Main input **2132234d97c878a75827fbc268fe8642d228f42d**.

**Conditional result.** For the 28 nonzero rank-two twists with a
gapped flat AP reference, the unmarked inputs below imply the three
marked estimates H2 of W/moments §2 on the physical row dictionary.
There is no bound on the number of labels. The estimate is on
increments and extraction records prior to the last pairing.
In particular, at degree four a separation $\epsilon$ in physical
units gains $a^{8/5+\log_L(4/3)}$ at the radii in (M6). At arbitrary
order (M6b) gains a factor $n_0^{-1}L^{-2J/5}$ per residual degree
in separated groups of insertions. The proof is mathematical, with
finite parts verified in Lean.

For division the main improvement is (M7). The pure scalar
contribution carries exactly the compensated empty integral $D_B$.
The remainder has a fourth power gain in the final source radius.
Under W/normalization (N4) this gives (R8) with a **single polynomial**
at every sufficiently late depth at each fixed side, for almost
every common target. (M9) specifies an optional slow growth window
if the inputs are available uniformly. Neither conclusion establishes
the required unmarked comparison.

| Read in order | Content |
|---|---|
| [Local analysis](local.md) | Physical clover and polar columns, distinct lifted arguments, enlarged Gaussian marginal and held-coordinate derivatives |
| [Anchored step](step.md) | Charge, three lists, unlimited connected sums, linear estimates for a single odd end and a short scalar |
| [Multiscale bound](multiscale.md) | Exact three-copy compression, scale induction, spatial filters, terminal remainder and conditional (R8) |
| [Receipt](receipt.md) | Reproduction, independent checks, scope and the earlier optional replay caveat |
| [Pins](pins.json) | Source commits, trees, paths, blobs, sibling ZIPs, November manuscript and toolchain |

## Physical law and exact target

Use F/anchors and F/sources with periodic $SU(2)$ links, equal
even sides $N$, $V=N^4$, the full real adjoint, all **four**
antiperiodic fermion seams, and $\theta=0$. For a closed binary
background $B$ of periods $b$ use probability Haar per link and
$$
 d\mu_B=\prod_e dU_e\prod_p W_\beta((-1)^{B_p}U_p),\qquad
 W_\beta(U)=e^{\beta\operatorname{Tr}U/2}
       \int f(V')f(U^{-1}V')\,dV'
$$
with fundamental trace and the original radius-$1/240$ bump.
Set $h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod2$.
Link signs can change the representative by a coboundary, pulling
back all spectators. They cannot change an adjoint holonomy or
identify partition functions of distinct period classes.

With the Hermitian Wilson $H$ at height one and chirality $\Gamma$,
take $D=(1+\Gamma\,\mathrm{sign}H)/2$, $C=J_{\rm spin}^{-1}\Gamma$,
$p(m)=\operatorname{Pf}(C[D+m(1-D)])$, $c_j=[m^j]p(m)$ and
$z_h=\int c_h\,d\mu_B$. Use **one** Majorana and the positive
Berezin exponent in increasing site, spin and real-color order,
$\operatorname{Pf}C=1$. The formal mass specifies coefficients.
A09 on the bare corrected support with the four-sign transfer
of F/anchors gives index $2h\bmod4$. With $2s_\pm$ the chiral
kernel dimensions, $s_++s_-\equiv h\bmod2$. The coefficient $c_h$
vanishes if $s_++s_->h$. Vacuum normalization uses $z_h>0$ after
the onset there, with **undivided** insertions integrated over the
original gauge law. The occupied rank homotopy A/occupied_bands (6)
away from the bare endpoint is used only on the smaller repaired
collar in W/transfer §1.

Restrict to $b=uv^T+vu^T$ with $u,v$ independent over $\mathbb F_2$
and $(1,1,1,1)\notin\langle u,v\rangle$. There are
$15\cdot14/6-14/2=28$ such classes, all $h=0$. The three characters
of the deck action on color are $u,v,u+v$ up to order. Adding the
four-sign spin character makes each nontrivial. The free meshes thus
have at least one half shift per color, giving a flat finite-box
lower momentum $\pi/n$. A dynamical field need not have this gap.
Among the other 36 classes are seven nonzero rank-two twists with a
periodic color, 28 rank-four twists with $h=1$, and zero flux.
No conclusion here extends the result to those classes.

Use the filled plus bra $\Omega_+$ and the paired occupied ket
$\Psi$ for $\Pi=(1+\mathrm{sign}H)/2$. With the A/occupied_words
erratum take $X=P_+ J_{\rm spin}a^\dagger_{\rm op}+P_-a_{\rm op}$,
$P_\pm=(1\pm\Gamma)/2$, so $X_i\Omega_+=0$.
Use odd sources on the left and the centered polynomial after
factoring out $\exp(\eta^T C^{-1}\eta/2)$. Keep the original
equation rows $a^{-1/2}v_i^TD_m$ before the ordinary rows
$\sqrt a\,v_j^T$, $D_m=D+m(1-D)$, the prescribed equation
subtraction $\exp(-\xi^T F_e D_m C^{-1} F_e^T \xi/2)$ with $F_e$
the equation stack before $D_m$, and the resulting mixed matrix
$v_i^TC^{-1}v_j$ as in F/sources. Only the centered comparison
words are estimated here. No marked scalar counterterm is added.

Take one chirality $\sigma=\pm1$, $\tau=-\sigma$. The $n_\sigma$
rows $f_j$ in the following formula are the original physical rows
**before** ordinary $\sqrt a$ dilation, with $a^2$ per site,
unit compactly supported $C^1$ profile on the common tile lift with
positive margin of F/sources 3–30,44–53,91–105 and a column of
$Y=F_{\rm clover}/g_{\rm bare}$ or its polar array,
$g_{\rm bare}=2/\sqrt\beta$. Use $T_i=-i\sigma_i/2$ on color.
With $e_{v,c,\tau}$ the first spin of a Weyl pair,
$$
 L_\sigma(f)=\sigma(fX)(\bar f J_{\rm spin}X),\qquad
 M_{v,\tau}=\sum_c L_\tau(e_{v,c,\tau}),\quad M_\tau=\sum_v M_{v,\tau}.
$$
The actual target of W/moments (W1) is
$$
 U_{\sigma,k,q}=\sum_{|S'|=k}
   \left\langle\Omega_+,\prod_{j\in S'}L_\sigma(f_j)
                     \frac{M_\tau^q}{q!}\Psi\right\rangle,\qquad
 I_{\sigma,k,q}=z_0^{-1}\int U_{\sigma,k,q}\,d\mu_B .
$$
Extract ordered odd labels by restoring $(-1)^k\sigma^k$ for the
$2k$ odd insertions since moving them left costs
$(-1)^{k(2k-1)}$. The even terms already contain $\tau$.
By W/moments (W2) each complete subset is nonnegative and vanishes
unless $k-s_\sigma=q-s_\tau\ge0$. The proof keeps all exact-zero
saturations on this stratum, including those with $c_0=0$.
It uses no low spectral projection, full-mass tilt or trace surrogate.

## Conditional inputs and what is derived

Take the actual A fit in A/overlap_ap_target_dec25 §1, $d=aN=3^i$
fixed, $L=3^{k_0}$, $n_0=32\cdot3^{j_0}$ the reference side of
division_small §1, $a^{-1}=n_0 L^J$, $n_s(i)=n_0 d L^s$,
$V_0=(n_0 d)^4$, $\beta=\beta_J^A-2\kappa_{\rm collar}\asymp J$.
Write $x_s=x+s\ell$, $\ell=11\log L/(3\pi^2)$, $y=x_{s+1}$,
$S_y=\exp((\log\log y)^2)$, $g_y=y^{-1/2}$, $t_y=g_yS_y$,
$b_s=\lceil\log^2 x_s\rceil$, $b=b_s$ in step estimates only,
$w_s=g_y t_{x_s}$. The positive displacement coordinate $t$ on the
real band is distinct from $t_y$. Fix the required output cover
reserves, then $L$ sufficiently large, letter weight $h_*$ large,
delay $x$ large, and $n_0$ as there, **before** using the common
fit. All sectors use its same depth- and period-dependent bare
numbers. No constant changes by tuning to a different flux.

1. **H0 and unmarked comparison.** Retain W/transfer §§2–4 H0–H1
   as explicit conditions, including the common analytic family
   with displacement $R_x z$, $R_x=x/[8(1+\log x)^{30}]$, and
   (T1) on the actual external unmarked arrays. We need their
   $w_s/500$ bound inside the $16w_s$ domain. Keep the exact
   ket transition preserving the plus pairing on arbitrary
   words, actual normalized likelihood laws, common $u_0^A$,
   classical, stationary and graph factors, fitted waves, guards,
   masks and all original A subtractions and redistributions.
   Use the same compatible auxiliary column, site frames, forests
   and repair choices at every shared step. W/transfer §3 discusses
   the sign ambiguity of a framed fundamental net. Compatibility of
   a previously chosen net is a condition. No change of it is made.
   The spare winding suppression on the unmarked flow and the
   weak-neighborhood estimates for (N4) remain outside this proof.
2. **Precise level of the unmarked hypotheses.** The following
   individual estimates in H1's source proofs are needed on these
   decks. If H1 denotes only the final neutral bounds, retain these
   as **additional conditions**. We require the unmarked branch
   formulas and bounds *before* summing the incident coefficients.
   They involve no marked input norm.
   * For the gauge integration use the local affine, channel and
     patch estimates N §§7–10, the likelihood and ratio bounds
     N (10.25)–(10.30), hard protectors, assigned-set expansions,
     tail and seed reserves, locality, cover geometry and admissible
     interpolation paths of N §§11–13 as used in A/occupied_startup,
     occupied_integrand and occupied_components §§2–5. Preserve the
     terminal regular dependence on links alone, and unmarked
     absolute factor bounds of division_small (1). Keep these on
     each relevant branch, with smooth directions through six and
     no differentiation of predicates. The marginal estimates for
     extra held coordinates are proved in local §§2–3.
   * Require the rectangular identity on intact data of
     occupied_determinant (6)–(7), the local comparison expansion
     with summed simplex costs of occupied_rotation and the
     individual lifted kernels of occupied_curvature §4 and
     occupied_inherited §2. Explicitly the open row with two
     distance moments costs $C L^{-3/2}$, including the argument
     without a projection at a raw end. Contractions have both
     matrix sums $\le b_L$ with attached length decay, also for
     the ordered and antisymmetrized rows. Use the small smooth
     variation and separate analytic word-kernel disk of
     occupied_wave 208–224, with the fitted bound (6). Require
     the guarded local linear interpolation estimates of N
     (13.6)–(13.11) on lifted patches as in occupied_inherited
     205–313. These are statements about the unmarked gauge
     response, kernels and their error bounds, independent of
     the inserted tensor. No estimate on the result of applying
     them to a charged coefficient is assumed.
3. **Derived marked operations.** From these ingredients the
   first-step bound, the single-increment gains $CL^{-7/2}$ and
   $CL^{-3}$ per prescribed occurrence, the arbitrary-order
   connected bounds and the active terminal cost follow in
   local, step and multiscale. In particular no control of a
   normalized external correlation function is an input.
   The first use of a lower bound on $D_B$ is multiscale §4,
   where (N4) is explicitly conditional on W's unmarked analytic
   estimates. A previously fixed target need not satisfy that
   generic selection. (M7) remains the bound in the actual units.

There is a precise limitation to using aggregated results alone.
A/occupied_components 60–72 restricts input entries to even,
charge-zero-mod-four arrays. Multiplying a ket transfer's output
on number classes displaced by one or three from the reference by
an arbitrary scalar leaves that restriction and the empty plus
pairing unchanged. It can arbitrarily amplify a nonzero one-end
image. This modification is a test of what follows from the
restricted estimates alone. It need not obey the rectangular
kernel formula. In particular differentiating only a bound on
neutral arrays cannot supply the open rows in item 2.

## Source interfaces and scope

A is **n1/research/overlap_adjoint_20261205** and F is
**n1/research/overlap_d11_nonexact_center_flux_20261226** at
[the pinned main tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research).
In citations occupied_X and division_X stand for A/overlap_occupied_X_dec24.md
and A/overlap_division_X_dec24.md. See also A/nonabelian_center_index,
measure_and_chiral, spectral_mass, overlap_occupied_words_erratum_dec28,
overlap_spectrum_local_dec25 and overlap_spectrum_exterior_dec25,
and F/anchors and F/sources. N is the
[pinned November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf).
The read-only prior packets are P (pfaffian) at
**b052ad2d600422a39d28ff89a068b74c13c8c0de**, low_list at
**74586ba7cadf0ff1af43efab241b58d87b858a72**, and W (positive_words)
at **8c24cb1ead6a933d3448a19077527f4b9e2f6d6b**. See particularly
low_list/words (R8) and W/transfer, W/moments, W/normalization.

The [frozen port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal/overlay/YM/CF/Matter)
uses YM.CF.SU.matter with Slot, each and triple in Rep.lean and
Pair.pairing and Pair.fullM in Pair.lean. Use an orthonormal real
adjoint frame for the color contractions here. In the
[November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF)
use the source interfaces Lat.seam, hop, shift, frame and band
in Lattice/Frame.lean, WilsonFrame.H0, H, gap and bounded in
Operator/Gap.lean, Safe.polar_square, Safe.polar_star, polarity_scalar,
WilsonFrame.overlap and gw in Lattice/Overlap.lean. In Fock/Pairs.lean
and Fock/Laplace.lean the relevant algebraic interfaces are coupl,
pairTerm, pairWave and pf. BPress/Pf/Wick.lean's wick divides by a
bra-ket overlap, and its unit assertion requires that denominator
nonzero. It cannot be used for the undivided zero strata. The
source interfaces specify conventions and boundaries. No donor or
port theorem about an external marked integral is invoked.

Open work includes unmarked H0–H1 including the individual bounds
above, verification for a specified auxiliary net and target,
resonant and odd sectors, and full analytic formalization. This
packet makes no claim of a continuum theory, mass gap, relative
sector weight, score, or change to any shared path or ownership.
