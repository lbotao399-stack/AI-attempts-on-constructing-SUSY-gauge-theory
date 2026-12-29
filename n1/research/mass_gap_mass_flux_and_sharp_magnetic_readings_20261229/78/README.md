# The two original magnetic readings and a sharp leading coefficient

Import `XuGap.Sprint78PairedBand`. The namespace is `XuGap.Sprint78`.
The public root import is `BandCount` from MagneticGrid. The only other
project input is the checked `XuGap.Sprint26Source` and its dependencies.

For the same final occupied graph, the original two response estimates
give **$16\epsilon/(25n)$** on all of minus spin and on the full reduced
space. With a further finite delay on the original grid sequence, the
two minimum norm ratios lie between **$0.701\epsilon/n$ and
$0.714\epsilon/n$**. A nonzero vector in both domains witnesses the
upper bound. In the ordered small-shift and late-grid regime the sharp
leading coefficient is **$1/\sqrt2$** for families of supplied bands.

The [English proof](PROOF.md) gives the estimates, their quantifiers and
the source of every physical input. The main new step is that the actual
site antiunitary pairs the two columns even after the regular occupied
directions are removed. Their effective response has just one singular
value. The proof also identifies the part of the shifted colour field
orthogonal to all six preferred columns.

## Using the theorems

Pass the original `s : Selection`, `g : ready s B n K`, `d : Band U B` and
`q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)`. Write $t=(1+s.D\,s.C)s.\epsilon$.
The main results require no final gap, measured response floor, kernel count or extra reality
condition. The trial tests are reconstructed in
[original_tests](../XuGap/Sprint78BandBounds.lean#L28).

| Lean result | Additional input | Conclusion |
|---|---|---|
| [effective_bracket](../XuGap/Sprint78GapInterval.lean#L25) | None | For either gap $\gamma$, $m/(1+18t^2)\le n\gamma\le m/(1-t^2)$, with $m$ computed from one effective column |
| [frozen_pair](../XuGap/Sprint78PairedBand.lean#L15) | `pairDelay s B ≤ n` | $16\epsilon/(25n)$ for both lower bounds, plus a witnessed upper bound |
| [three_fifths](../XuGap/Sprint78OriginalGrid.lean#L50) | Same delay | Both lower bounds in literal $3\epsilon/(5n)$ form |
| [original_band](../XuGap/Sprint78OriginalGrid.lean#L37) | Same delay | Four/zero, the actual kernel, two lost directions, surviving Gram and a separate diagonal proof with coefficient $\sqrt{11/24}-3/64$ |
| [original_grid_window](../XuGap/Sprint78Calibration.lean#L65) | Fix $j$ with $s.J\le3^j$ | One tail in $l$ for every $i$, $n=32\cdot3^i3^l$, with both numerical endpoints above |
| [calibrated_tail](../XuGap/Sprint78Calibration.lean#L49) | $0<r\le1/8$ | A common threshold on ready grids with $\lvert n\gamma/\epsilon-1/\sqrt2\rvert\le6t+2r+18t^2$ |
| [sharp_tail](../XuGap/Sprint78PairedBand.lean#L37) | $\rho>0$ and $t\le\rho/14$ | A common threshold on ready grids with error at most $\rho$ in the leading coefficient |

[pairDelay](../XuGap/Sprint78OriginalGrid.lean#L18) is the maximum of the
preferred `common_gram` and moved `response_error` thresholds, with cost
$2B+s.D$. The choice in `ready` alone only guarantees `responseBound`.
[original_grid_tail](../XuGap/Sprint78OriginalGrid.lean#L65) proves that
readiness and the extra delay hold together on the original powers of
three times 32. The proof of the narrower interval uses
[fine_readings](../XuGap/Sprint78FineDelay.lean#L15) with $r=1/20000$.
It preserves the selection, patch and comparison constant.

## Scope

The public pin places this finite magnetic reference estimate in the
U14 input chain toward U17. It concerns the periodic auxiliary box.
The full interacting stationary history and its uniform comparison,
the physical shared normalization, and the selected-sector nonzero
scalar remain separate obligations. No unconditional mass gap follows.
The coefficient statement concerns the ordered regime in the theorem.
For fixed positive $t$, the grid limit alone leaves an explicit error.


## Order of the choices

Fix a selection and a comparison constant. All conclusions concern
Bands supplied in the specified open patch on ready grids. For the
$16/25$ floor take the maximum of the preferred common Gram and moved
per-column response thresholds in addition to readiness. The
`responseDelay` specification supplies only the compressed response.
For the $[0.701,0.714]$ window take the fine reading threshold at
$r=1/20000$. For a joint statement take the maximum of these delays.
At any fixed $K=3^j\ge s.J$ one lower cutoff on $l$ works for every
$i$ on $n=32\cdot3^i3^l$. For any $\rho>0$, first require
$t\le\rho/14$, then take the fine tail with $r=\min(\rho/4,1/8)$.
Both normalized minima are within $\rho$ of $1/\sqrt2$.
Consequently the coefficient is sharp along supplied families
with $t\to0$, $v\to1$ and $\delta/\epsilon\to0$. No uniform cutoff
over selections or exact fixed-shift limit is claimed.

[Finite-displacement analysis and sharper constants](../Response/README.md) uses the same readings. The [kernel and trial spaces](../../mass_gap_physical_pair_slots_and_boundary_spectra_20261229/26/PROOF.md) and [two-column estimate](../../mass_gap_physical_pair_slots_and_boundary_spectra_20261229/Band/README.md) supply the earlier comparison.
