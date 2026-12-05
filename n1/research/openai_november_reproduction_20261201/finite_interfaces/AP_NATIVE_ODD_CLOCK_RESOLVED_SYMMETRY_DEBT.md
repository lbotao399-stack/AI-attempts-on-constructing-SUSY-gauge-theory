# Clock-resolved symmetry defects in the original native AP odd cubic

Retain the original canonical real onsite cubics, original source half factors, ordinary anti-periodic (AP) seam, and the normalized Wick polynomial of AP_NATIVE_ODD_SPACETIME_TWO_STUB_CANCELLATION and AP_NATIVE_ODD_UNEQUAL_MARKED_BUFFERS. In particular, the Wick polynomial is \(-\det C+a^TCb\), not just the determinant. Work in the same packed-cluster regime, \(|m|\le 1/N\), with sufficiently separated cluster slots and fixed bounded rank per slot. Both marks use their original flat source slots. The two marks stay at cyclic distance \(\ge\alpha N\). We improve the one-cross bound by charging the asymmetry only at the actual slots where it occurs. A nearby cluster with **zero** symmetry defect costs zero in this bound, even if it strongly changes the history.

## 1. Dressed marked attachment to an individual interface

Use a single comparator pair \(U,V\) on a common admissible packed union of cluster slots; unchanged slots can be included with zero change. At cut scale write \(w(d)=(1+d)^{-3}\) using physical cyclic distance, with bounded cut-placement offsets absorbed into the constants. Let \(V_j^\Delta,W_j^\Delta\) be a local difference factorization for one cluster, with bounded rank and bounded coordinate row/column \(\ell^1\) norms, after extracting the size \(\epsilon_j=\max_{\ell\in j}\|\operatorname{Ad}U_\ell-\operatorname{Ad}V_\ell\|\). The cut difference is a sum of \(\epsilon_j V_j^\Delta W_j^\Delta Q_0\). This follows by separately telescoping the actual ordered native slice transfers in each slot, and using \(b_U^{-1}-b_V^{-1}=-b_U^{-1}(b_U-b_V)b_V^{-1}\). No interpolation between histories, admissible or otherwise, is needed.

The full histories satisfy the pointwise dressed attachment estimates
\[
 \|{\cal M}_x G_U V_j^\Delta\|,\ \|W_j^\Delta Q_0G_V{\cal M}'_x\|
 \le C w(d(x,j)).
\]
Here \({\cal M}_x,{\cal M}'_x\) are the original source projections and half factors, and \(G_U,G_V\) are the full AP resolvents. To prove this, substitute \(G_U=G+GV(I-K)^{-1}WQ_0G\). The direct free term has the claimed Fourier bound. In each nontrivial term with \(r\ge1\) interface visits, the path runs from \(x\) to the specified \(j\), through \(r\) labels. Its two exterior edges obey \(Cw\) (also at coincident cuts); each internal edge has norm bounded by \(Cw\) and row/column sums \(\kappa<1\) after multiplication by a diagonal inverse \(B_i\). These are the original separated-cluster bounds; choose the fixed gap large enough once. At least one edge is \(\ge d(x,j)/(r+1)\). Reserve that edge for \(C(r+1)^3w(d(x,j))\). Sum the labels on the remaining two chains from their fixed roots \(x,j\); an exterior free edge contributes a bounded sum by clock packing. Reserving an exterior edge leaves \(r-1\) small sums, whereas reserving an interior edge leaves \(r-2\). Summing over the at most \(r+1\) positions and then over \(r\) proves the bound, including paths with repeated nonconsecutive visits. The right attachment is proved with column sums. In particular, scattering arbitrarily many times at nearby **symmetric** slots does not turn a genuinely far asymmetric slot into a nearby one.

Exact two-history inverse differencing, with the CAR contact unchanged, now gives
\[
 |C_x(U;p_a,p_b)-C_x(V;p_a,p_b)|
 \le C \sum_j \epsilon_j(1+d(x,j))^{-6}. \tag{1}
\]
Both end factors attach to the *same changed slot*. Applying two independent Hilbert norms and a worst-case displacement would erase this localization.

## 2. Apply (1) to exact reflected histories

For each mark \(x\), use the spatial-conjugacy and centered physical time-reversal comparisons of the earlier cancellation proof. These compare complete native histories with exact free halves and the same seam. Their union with \(U\) must separately be admissible for (1); no such assertion is made for a generic gauge tape. Let \(\epsilon^{\rm sp}_{x,j}\) and \(\epsilon^{\rm tm}_{x,j}\) be the corresponding local adjoint differences. Spatial reflection compares a within-mark off-diagonal entry to its complex conjugate; centered time reversal compares it to minus its complex conjugate, by the unchanged contact. Consequently, the real and imaginary parts charge their own defect distributions. Put
\[
 A_x=\min\left\{h_x^{-5},\
 \sum_j \frac{\epsilon^{\rm sp}_{x,j}+\epsilon^{\rm tm}_{x,j}}{(1+d(x,j))^6}\right\},
\]
where \(h_x\) is one plus the distance to the original active cluster set. The physical one-cross sector is bounded by \(CN^{-3}A_sA_t\), and the resulting full relative estimate is
\[
 |r_U/r_0-1|\le C\left(h_s^{-2}+h_t^{-2}+N^6 A_s A_t\right).
\]
Here \(r_0\ge c_\alpha N^{-9}\) and the determinant error are the inherited native ones. In particular, if each genuinely asymmetric slot stays at distance \(\ge cN\) from both marks, \(A_x=O(N^{-5})\) even for \(O(N)\) such slots (or \(O(N^{-6})\) for bounded count). The relative one-cross error is then \(O(N^{-4})\) (respectively \(O(N^{-6})\)), even when the nearest **symmetric** support is at a fixed large distance. Increasing that fixed distance once makes the determinant error small enough for a positive fixed-history normalized margin; it need not grow as \(N^{3/5}\). An admissible geometry is a symmetric \(N/3\)-periodic reference with isolated spatial-conjugate defects at symmetric slots a fixed large distance before and after each mark, plus a new isolated defect near clock \(N/12\). Under reflection around clocks \(0,N/3\), the new slot and all its comparator images remain macroscopic distances from both marks. The symmetric reference need not be pointwise color-diagonal. This is not a positive-measure or interacting critical trajectory claim.

## Replay

The verifier retains the earlier exact native selected-spin transfer, canonical cubic projections and free source halves on the \(12\times3\times1\times1\) fixture. It additionally checks the **full matrices** in a localized two-slot perturbation of a genuine noncommuting-adjoint period-four reference by exact telescoping and AP inverse differencing, then checks the physical within-mark blades at the two prescribed \(N/3\) marks. A second replay checks cyclic long-edge decompositions and exact integer remote-defect scalings. Finite-field identities check algebra and signs; the asymptotic norm estimate rests on the proof above. No score gate closes.

The replay passed **119,198** exact comparisons. The localized two-slot perturbation changes the two corresponding projected vectors to ((880,312,78)) and ((895,826,647)) modulo 1013, versus zero at both reference marks.
