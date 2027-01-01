# Original CellComplex faceWhole degenerate direction interface correction

B1 identified exact overstrong old native faceWhole. Original physical elementary plaquette is j≠i (primary pp943–945 elementary square); actual physical gauge admission uses μ<ν. The degenerate algebraic expression plaquetteGroup U x j j = U(x,j) U(x+j,j) U(x+j,j)^-1 U(x,j)^-1 = 1 for every array, independently of any geometry. Its chord is exactly 0. At an actual integer cut, consecutive j-directed edges on opposite sides are not in one retained cell closure, so demanding their membership is truly false of original cells. Keep all final curvature-cap theorem conclusions for all indices by handling j=i algebraically; no physical assumption weakened.

Exact source files: OriginalActualRepairReferenceCell851.lean SHA 0295bfb4f31e4cb3ea26aa47fc306b6a97b3ef72c308e50a6a2e2d86e6364686; OriginalActualRepairReferenceGenerated851.lean SHA 3f8361164953d5df241d36e6b628d3d987854eb7542755b63d8e03e96d9fadbd. Direct consumers search on accepted b1-native (excluding duplicates integrated) shows only .faceWhole uses in repairedReferencePlaquette and actualCellFitPlaquette. ActualCellFitPlaquette only direct caller generatedReferenceCap in same source. Other downstream generatedCompatiblePlaquette, framedReferenceCap, actualNetReferenceCap, actualCompactReferenceExists preserve theorem statements, no changed invocation. No faceWhole/actualCellFitPlaquette callers in inspected d01, corrected-first-held, variable-m or Author core. Native source patch only, root compiler.

## Patch A OriginalActualRepairReferenceCell851.lean
Change structure field beginning:
    faceWhole:∀x j i, (x,j)∈closure (faceCell x j i) ∧
to:
    faceWhole:∀x j i,j≠i→(x,j)∈closure (faceCell x j i) ∧

Add after namespace variable n/Cell or before repairedReferencePlaquette (already opens ActualFiniteSU2OverlapU01, ActualU1GaugeAdmissionU01, ActualRepairPathCompatibility851 and ActualNativeQuaternionChord851):
    theorem actualRepairDegeneratePlaquette (U:Config n)(x:Site n)(j:Fin 4):
        plaquetteGroup U x j j=1:=by
      unfold plaquetteGroup
      group

    theorem actualRepairDegeneratePlaquetteChord (U:Config n)(x:Site n)(j:Fin 4):
        chord (plaquetteGroup U x j j)=0:=by
      rw [actualRepairDegeneratePlaquette]
      unfold chord traceReal
      rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
      norm_num [Matrix.trace,Fin.sum_univ_two]

In repairedReferencePlaquette keep all old arguments/result:
    ... chord (plaquetteGroup (repairedReference C U a g) x j i)≤4*R:=by
      classical
      by_cases hji:j=i
      · subst i
        rw [actualRepairDegeneratePlaquetteChord]
        positivity
      let c:=C.faceCell x j i
      obtain ⟨f,hf⟩:=repairedWholeCellFit C U a R g ha hR hBoundary c
      rcases C.faceWhole x j i hji with ⟨h1,h2,h3,h4⟩
      ... body originally existing unchanged.

## Patch B OriginalActualRepairReferenceGenerated851.lean
Internal actualCellFitPlaquette for degenerate direction cannot derive 0≤R from passes on an empty cell closure (vacuous negative R fit). Add explicit hR:0≤R argument; generatedReferenceCap already carries hR:∀k,0≤R k. Keep all-index conclusion:
    theorem actualCellFitPlaquette (C:CellComplex (n:=n) (Cell:=Cell))
        (V:Config n)(R:ℝ)(x:Site n)(j i:Fin 4)(hR:0≤R)
        (h:passes C V (C.faceCell x j i) R):
        chord (plaquetteGroup V x j i)≤4*R:=by
      by_cases hji:j=i
      · subst i
        rw [actualRepairDegeneratePlaquetteChord]
        positivity
      obtain ⟨f,hf⟩:=h
      rcases C.faceWhole x j i hji with ⟨h1,h2,h3,h4⟩
      ... rest unchanged.

In generatedReferenceCap, replace single call:
    have hp:=actualCellFitPlaquette C (generatedReference C U a R rank net K) (R (rank c)) x j i hfit
with:
    have hp:=actualCellFitPlaquette C (generatedReference C U a R rank net K) (R (rank c)) x j i (hR (rank c)) hfit

This keeps generatedReferenceCap's original all-index conclusion and all downstream callers unchanged. faceCell remains total; for j=i actual constructor may return any canonical existing owner (e.g. owner of first edge), because no geometry premise is required and degenerate loop chord identically zero. No need to impose false consecutive-edge containment. The actual whole cell dimension/fit theorem remains unchanged. Degenerate zero proof explicit, no weakening of nondegenerate real geometric statement.
