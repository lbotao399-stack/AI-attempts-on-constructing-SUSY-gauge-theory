# Actual selected stored MID conductance from corrected raw clipping and independent hard-fine repair

Literal corrected source: corrected-first-held-native/ActualFirstHeldSameXDistinctP1432.lean, def ActualFirstHeldPhysicalCoordinates.repairedSameX. Let U_f* = actualOccupiedReferenceField(A.rawNative(z)), Vs = fermionLinks(U_f*) converted to the actual MID chart, Vraw = A.rawMID(cutF,z), Us the independent actual coarse reference repair, and X = repairedFine(L,Us,Vraw,actualAuxiliaryUndoFrame(Vraw,forest),d0,χ). It returns (Vs,Us,X,X). Raw strength reads actual hard-fine U, not X/Vs. Crucial: X clips RAW MID Vraw, not Vs. Centered translation changes no numerical conductance under the same coordinate identification.

Original Repair §§2–3 (blob 675aca93ccc4f06c717cfcd21657901feff34368) gives the literal clipping in the retained auxiliary tree gauge: for raw MID link v and coarse replica u, r=v u⁻¹, replacement x=exp(χ(||1−r||²/d0²) log r)u, with constant zero Lie coordinate outside the chart. χ=1 for argument≤1 and χ=0 for argument≥4. Use the original accepted exact local no-seed plateau with both hard-fine raw-pass windows and relative discrepancy. This is an actual numerical conductance source, not universal smallness.

## 1. Exact SU(2) adjoint link discrepancy

If g,h∈SU(2) with gh⁻¹ eigenvalues e^{±iθ}, θ∈[0,π], then in the Paper.Step01 Pauli-basis complex color representation,

    ||Ad(g)−Ad(h)||_{2→2}=2|sin θ|.

Ad(h) is unitary and Ad is a homomorphism, so the norm equals ||Ad(gh⁻¹)−I||. Unitary conjugate the normal SU2 matrix to diag(e^{iθ},e^{-iθ}); its conjugation may be chosen SU2 by a phase. The complex traceless matrix basis consists of one diagonal direction and two offdiagonal directions with eigenvalues 1,e^{2iθ},e^{-2iθ}. This orthogonal decomposition is isometric to the Paper Pauli basis under HS normalization, so the normal operator difference has norm 2|sin θ|. Universal bound2 follows, as does ≤2||g−h||op, since ||g−h||op=2|sin(θ/2)|. No entry-to-row factor or gauge assumption.

## 2. Actual clipping discrepancy PLUS actual independent fine repair

On one original MID link e in shared actual retained tree gauge, let r_e=v_e u_e⁻¹, θ_e=arccos(Tr r_e/2)∈[0,π], and f_e=χ(||1−r_e||²/d0²). Inside the original Lie chart the relative x_e v_e⁻¹ is exp((f_e−1)log r_e), by commuting the SAME Lie coordinate. Outside the chart f_e=0 and x_e=u_e, so the same norm formula holds. Undoing the same tree gauge multiplies both adjoint matrices by common left/right unitary factors, preserving difference norm. Actual clipped-to-raw MID conductance is EXACTLY

    α_e = 2|sin((1−f_e)θ_e)|,

including plateau α=0 and outer f=0, with α≤2. This is zero on a true local unmodified plateau, not a made-up error parameter.

The independently repaired Vs is NOT the clipping input. Let e1,e2 be the two true hard-fine stored halves of e, including wrap. Define γ_ei(z)=||Ad(U_f*(ei))−Ad(U(ei))|| on the same actual physical draw. Exact hard-two product and unitary telescope give ||Ad(Vs(e))−Ad(Vraw(e))||≤γ_e1+γ_e2. Thus the actual selected conductance of the original region hybrid satisfies

    ε_e(z) := ||Ad(X(e;z))−Ad(Vs(e;z))||
           ≤ min{2, α_e(z)+γ_e1(z)+γ_e2(z)}.

The exact value, not merely its upper bound, may be used in the root series. Each γ vanishes on its actual fine raw-pass full repair window. On the complete original no-seed stencil both vanish and α=0 by the true same-tree predictor/discrepancy plateau. Conversely an arbitrary assigned link in a seed region may have order-one ε; do not call it O(τ). Derivative estimates differentiate actual matrices on a fixed original smooth chart, not the nonsmooth norm, spectral angle or Borel membership.

## 3. Actual chosen finite region and one true root weight

Use the original actual region graph and priority from ActualComparisonHybridRegionComponents432 (sharing actual plaquette/endpoints), true assigned changed support C and C_j={e∈C:regionOf(e)=some j}. Original successive stage j→j+1 numerical conductance equals ε_e on C_j, is zero outside by actualHybridMidField_successive_eq432. The inner single-link telescope of the accepted conductance note uses just these actual numerical endpoints, not a new physical priority; finer subhybrids need not be admissible (offcap extension suffices). Weighted rooted projector Δ price ≤C_bare Σ_{e∈C_j} ε_e(z), with fixed genuine H,D,T constants and exact label/read/weight grammar. Its value budget ≤2|C_j| for any separated chart, zero on true complete no-seed stencil. For a mixed chart with measured clipping and hard-half discrepancies, use refined bound in the SAME normalized marginal, not independently by half or mark.

Original Integrand says actual potentially changed links are within fixed enlarged stencils about true typed seeds, assigned once in actual 500b owner halos, no plaquette meeting two different groups. Exact owner restriction and readMap still required to sum local card per true owner; genuine seed reserve pays exp(C·card) as in earlier comparison role. This closes the corrected physical ε definition and deterministic relation to actual clip and independent hard-fine repair, not a theorem every changed region is weak. Actual selected graph/role guard, historical K, all-reference hierarchy and full hIso/Step05 remain distinct.

Both B1 and Cold2 narrow-accepted the above mathematics. Display cleaned without changing scope; no native replay.
