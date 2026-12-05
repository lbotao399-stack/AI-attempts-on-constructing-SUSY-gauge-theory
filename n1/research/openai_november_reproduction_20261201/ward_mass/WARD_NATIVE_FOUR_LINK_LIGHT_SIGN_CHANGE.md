# Opposite light and heavy Ward signs in the same four-link conditional

Continue the exact four-link Haar geometry of WARD_NATIVE_FOUR_LINK_HAAR, at the same \(N=36,\ \beta=4\log36\), same true Wilson gauge weights, AP seam, clock, source clovers and complete signed current rows. The four integrated links are clocks \(0,5,6,11\), and all other links remain frozen to the identity. The bare mass now is \(-1/2592\), not \(-1/2\). The only change in the propagator is the original mass \(w=4+m-\sum_i \cos p_i\). Wilson conditional weights and exact angular/radial nodes do not depend on the fermion mass: their full sea and cofactor dependence is inside each row. Pure-Wilson normalization is used only to form the raw vector \(I(m)\); the true absolute law normalizes it by \(a(m)>0\) afterward.

All 12 source-radius/angle cases replayed with 14,736 physical spin-24 solves and 252 off-grid output comparisons, while retaining the genuine coupled spectator pair. Uses the old nonzero-radical Fourier form for this endpoint and its independently proved AP-regular form for an overlapping native comparison on case \((1,1,0)\): all seven original interval rows overlap. The new regular runner also evaluates the actual zero bare mass for this case, including the zero-spatial-momentum kernel rather than dropping that mode, and all 21 off-grid checks pass. Its case result is saved as an independent snapshot, not a full zero-mass Haar result.

The original signed *products of independently integrated rows* obey these certified bins in the original free-sea units at \(m=-1/2592\):
\[
 P\in(9.1705,9.1706)\,10^{-46},\qquad
 \widehat\delta\in(1.82575,1.82576)\,10^{-43},\qquad
 I_{\rm vac}\in(0.983479,0.983480).
\]
The earlier fully identical four-link geometry, at \(m=-1/2\), has \(P<0,\ \widehat\delta>0\). Thus this is a genuine conditional sign change in \(P\), not a source pivot or selected reference-bin change.

At each mass in this real interval the free AP denominator is strictly positive: \(w\ge1+m\ge1/2\) and the temporal momentum never vanishes. Free-sea normalized undivided rows are continuous in the real mass and links (the interaction cofactors are polynomials in matrix entries with the nonzero free prefactor). Compact integration preserves continuity. Also \(a(m)>0\) by the positive pure Wilson density and the raw vacuum at the all-identity configuration, which is one in free-sea units. Therefore the **actual normalized conditional \(P\)** has a root somewhere between these endpoints. Positivity of \(\widehat\delta\) at the two endpoints does not guarantee it is nonzero at a root. No unrestricted exterior integral or uniform-cutoff B08.3.3 result is asserted.

Replay the AP-regular case runner with arguments `-1 2592 i j t` (also accepts mass zero and other real rational masses in its verified free branch), or use the saved exact negative-endpoint JSONL and combine script. The latter verifies the 110 original aggregation checks and three exact endpoint bins.
