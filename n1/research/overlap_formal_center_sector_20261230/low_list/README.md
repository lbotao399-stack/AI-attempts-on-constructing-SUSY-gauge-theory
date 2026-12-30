# Low spectral lists of the adjoint Majorana source

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· standalone second-wave supplier to
[#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· adjoint overlap · D11 · 29 December 2026 UTC.
Human operator Renko6626. OpenAI Codex analysis and internal review.
See [verification and provenance](receipt.md). No assessment change.

**Result.** At fixed sufficiently large physical side, for the physical
clover and polar source tags of F (20)–(21), we improve the low projected
row bound, obtain a factorial improvement for high source degrees and
bound the large-rank tail of the undivided integral. In the same measure,
some fixed dictionaries have strictly nonzero **signed** responses on
each sufficiently fine lattice at the first degree missed by the
leading vacuum law. The absolute uniform estimate for the remaining
low degrees is open.

| File | Result and extent |
|---|---|
| [Projection](projection.md) (1)–(4) | $\|\Pi_t v\|\le C_d\rho$, with $\rho^2=(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$ and $t=\beta^{-1/10}$. The bad set is exponentially negligible in the clipped gauge integral. Uses the original pure tile and pressure inputs. |
| [Physical lists](lists.md) (5)–(11) | For $2r$ physical low rows, a factor $(r!)^{-1/2}$ beyond individual row bounds. In F (20) the relative high error becomes $O_{d,R}((1+\log\beta)\beta^{-7/120})$. Absolute tail control for $r\ge C_*V(1+\log\beta)^{33}\beta^{-3/2}/\log N$. The remaining sufficient scalar test clips at $Aa\rho^2 j^{-5/2}$. |
| [Mass coefficients](coefficients.md) (12)–(15) | Recover the previous scalar envelope exactly by decreasing thresholds. An alternating polynomial iteration with $q=O(\log K)$ recovers a uniform integral criterion for either threshold family. With $q=1$ the full coordinate-square bound diverges for both parities. This is a counterexample to that relaxation only. |
| [Physical detection](detection.md) | Existence of fixed finite physical dictionaries for missing degree $2h+4$ and higher pure-kernel strata. Paired same-Weyl words have a common sign. This uses smooth index and compactness inputs and yields no asymptotic lower rate. |
| [Positive words](words.md) (R1)–(R8) | A separate reduction of absolute marked variation to particular positive, unfiltered centered words. Under the additional all-degree assumption (R8), nonempty ordinary excess is $O_{d,R,\varepsilon}(a^{1-\varepsilon})$. No such twisted-sector assumption is treated as established. |
| [Finite proof interface](receipt.md) | Standalone Lean on exact integers, both compiler pins, exact polynomial and row checks, scope of the source correspondence and adversarial review. |

## Prescription and trajectories

Use F/sources lines 3–30, 44–53, 91–105, 176–218 and 307–398.
Take periodic $SU(2)$ links, equal even $N=32\cdot3^i$, $V=N^4$,
$a^{-1}=32\cdot3^j$ and $d=aN$. First send $a\to0$ at fixed large
$d=3^{i-j}$ with the test support strictly inside a physical tile of
side $an$, $n=16\cdot3^{j+c_0}$ for fixed $c_0$ and $i\ge j+c_0$.
Keep $\beta/\log N$ in a compact positive interval, including the
original fitted AP family of F with its actual common target and
depth- and period-dependent gauge coupling from the untwisted fit.
No fit of an external sector is assumed. The constants here may
depend on $d$. We do not take the volume limit. The faster D11
geometry is outside this note.

For a closed binary plaquette field $B$, the zero-angle gauge density is
$$
 d\mu_B=\prod_p W_\beta((-1)^{B_p}U_p)\prod_e dU_e,\qquad
 W_\beta(U)=\exp(\beta\,\mathrm{Tr}U/2)\int f(V)f(U^{-1}V)dV
$$
with original smooth radius-$1/240$ bump and probability Haar. Every
supported component is retained. The four fermion cuts are all AP.
With the Hermitian mass-one Wilson matrix $H$ on signed adjoint hops,
chirality $\Gamma$, spin matrix $J_{\rm spin}$ and $K=6V$ set
$$
 D=(1+\Gamma\,\mathrm{sign} H)/2,\qquad C=J_{\rm spin}^{-1}\Gamma,\qquad
 p(m)=\operatorname{Pf}\big(C[D+m(1-D)]\big),\qquad c_j=[m^j]p(m).
$$
One $2K$-coordinate Majorana field has positive Berezin exponent
and orientation site, spin, real adjoint color, with $\operatorname{Pf}C=1$.
Let $\sigma_j$ denote the singular values of $D$ in nondecreasing
order **once per skew pair**. Write $s=\dim_\mathbb C\ker D/2$ and
$h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2$ for the
periods of $B$. By A09 and quaternionic multiplicity $s=h\bmod2$.
For $H_r=\prod_{j>r}\sigma_j$, the mass formula gives
$c_h=H_h$, which vanishes on $s>h$. Use $z_h=\int c_h\,d\mu_B>0$
past the onset of F/anchors. The leading law is $c_h\,d\mu_B/z_h$.
For $h=1$ the massless vacuum itself is zero. All original massless
source variations integrate the **undivided** coefficients against
$d\mu_B/z_h$. A balanced odd-sector mass-coefficient reading is a
separate observable.

Write $Y=(F_p^i/g)$ for the six corrected four-leaf clovers in the
lift, $g^2=4/\beta$, $P_{\rm pol}=(YY^T)^{-1/2}Y$ at full row rank
and zero otherwise. Take a column $h_{I,p}$ of either array and
$v_{x,\alpha,c}=a^2 f_\alpha(ax)h_{I,p,c}(x)$ for a unit $C^1$
spin profile of fixed compact support. Odd sources go on the left,
equation rows $a^{-1/2}v^T D_m$ first, ordinary rows $\sqrt a\,v^T$
second, with the prescribed equation contact subtraction of F (16).
This leaves the common mixed exponential with entry $v_i^TC^{-1}v_j$
and an ordinary polynomial. With $CD=Q(\bigoplus\sigma_j J)Q^T$
and $J_{12}=1=-J_{21}$, the $2r$ ordinary coefficient at pair set $I$
is $(-a)^r\det Q\,\det(V_o\bar Q_I)\prod_{j\notin I}\sigma_j$
for the selected undilated rows of $V_o$. Group by identical lists
of selected singular values before taking variation. In field order
there is a further $(-1)^r$. The low term retains every list entirely
at $\sigma_j\le w=a\beta^{-1/40}$, including zeros and the empty list,
and the whole mixed factor. The norm sums absolute coefficients over
lists and tags with products of radii of total budget $R$. Countable
summable lists follow by exhaustion wherever these bounds apply.

A compensating link sign and change $B\mapsto B+de$ preserve adjoint
hops, corrected faces, all these arrays and the integrals with
spectators pulled back. Moving spin cuts requires the site sign on
the rows too. The comparison makes no identification of different
periods, fundamental holonomies, vacuum laws or relative sector weights.

## Source key

All paths A, F, W below are under
[the pinned research tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research).
The [pin list](pins.json) includes Git tree and blob IDs, the original
#907 input, #914 and #936 history, frozen port and donor. Abbreviated
citations in the notes use the following map.

* F is [overlap_d11_nonexact_center_flux_20261226](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226).
  Read `anchors.md`, `sources.md`, `pressure.md` and
  `independent_volume/spectrum.md`. F (16), (20), (21) refer to
  [the actual source formulas](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L176-L398).
* A is [overlap_adjoint_20261205](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205).
  Regulator, slice chart and low count mean `overlap_spin_regulator_dec25.md`,
  `overlap_slice_gaussian_dec23.md` and `plaquette_low_mode_count.md`.
  The clover convention is `ward20_current_and_defect.md` lines 62–74.
  Occupied words, division square and chiral clover mean
  `overlap_occupied_words_dec24.md`, `overlap_division_square_dec24.md`
  and `overlap_clover_chiral_dec23.md`. Smooth index, smooth singular
  values and chiral separation review mean `smooth_index_bridge.md`,
  `smooth_thermal_singular_values.md` and `chiral_bilinear_separation_law_review.md`.
  The zero-period seed uses `thermal_charge_one.md` and
  `theta_response_dec29/vacuum.md`.
* W/planes means [wilson_clover_planes_dec23.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/november_majorana_transfer_20261201/wilson_clover_planes_dec23.md#L63-L196).
  Only its pure gauge open-chart comparison is used.
* P is the separate local first packet `b052ad2d600422a39d28ff89a068b74c13c8c0de`,
  tree `107c3cb5267cb9b1d944ebf92c5cbbdc157573cf`, sibling `pfaffian/`
  in that commit. P/degree and P/envelope denote `degree.md` and
  `envelope.md`. They are read-only inputs. The exact ZIP of that
  packet has SHA-256 `ba81f9980e1c22fcfdd7ca7e8575d2dc829b3174a9fa7dddcba015071a8ba1bd`.

## Remaining analytic questions

The gauge integral in (9) is uncontrolled for the ranks below (10)
apart from the explicitly treated cases. Criterion (11), the
equivalent mass-coefficient test (14) and the independent hypothesis
(R8) identify outstanding estimates. None follows here from the
known pressure bound. No converse from arbitrary field-dependent
fine rows to the physical tests is asserted. [#1628](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190664690)
uses $m=a\rho_{\rm sea}>0$ at each regulator and a mass-dependent
local subtraction. See [the recorded scope](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/mass_gap_d01_common_residual_trajectory_20261229/D01_COMMON_SCOPE_RECEIPT.md).
That result supplies no exact-zero external-sector estimate used
here. We make no sharp massless limit, external calibration, relative
sector weight, volume limit, interaction, confinement, mass gap or
reconstruction claim. The maintainer's #1639 project and all shared
files remain outside this lane.

## Replay

Use Python 3.12 with SymPy 1.14.0 and the official Lean 4.19.0 or
4.32.0 binary on `PATH`. From the extracted lane run

```sh
python3 -I -B replay.py
```

[The receipt](receipt.md) gives additional Git checks, command lines
and the scope of each formal statement.
