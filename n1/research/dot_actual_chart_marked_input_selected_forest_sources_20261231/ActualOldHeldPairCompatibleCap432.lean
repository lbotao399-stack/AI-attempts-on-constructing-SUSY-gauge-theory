import ActualOccupiedHeldPhysicalRepairPair432

/-! Actual old ordinary held pair: real selected cell boundary
fits and true auxiliary forest roots give exactly the compatible
cap on the clipped RAW column X, not just on the separately
repaired Vstar. No new fit record. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Undoing the literal Haar frame preserves the exact original
selected repaired-reference plaquette cap, including failed cells. -/
theorem actualOccupiedReferenceFieldPlaquetteCap432 {Cell:Type}
    (U:Config n)(g:Site n→SU2)(C:CellComplex (n:=n)(Cell:=Cell))
    (a R:ℝ)(fit:Cell→Site n→SU2)(ha:a≤R)(hR:0≤R)
    (hBoundary:∀c,¬passes C (gaugeFrame g U) c a→
      ∀ e∈C.closure c,C.owns e≠c→
      chord (fit c e.1*repairedReference C (gaugeFrame g U) a fit e*
        (fit c (advance e.1 e.2))⁻¹)≤R)
    (x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (actualOccupiedReferenceField U g C a fit) x j i)≤4*R:=by
  unfold actualOccupiedReferenceField
  rw [gaugeFramePlaquetteChord]
  exact repairedReferencePlaquette C _ a R fit ha hR hBoundary x j i

variable {FineCell CoarseCell:Type}

/-- Same old single-grid physical V and coarse U, actual selected
fine/coarse records, and true physical centered parent-forest
roots. Both numerical compatibility conditions concern X. -/
theorem actualOldHeldPairCompatibleCap432
    (L:ℕ)(hL:0<L)(hn:n=L*m)
    (V:Config n)(U:Config m)(gf:Site n→SU2)(gc:Site m→SU2)
    (CF:CellComplex (n:=n)(Cell:=FineCell))
    (CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (fitF:FineCell→Site n→SU2)(fitC:CoarseCell→Site m→SU2)
    (aF aC RF RC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths n)
    (haF:aF≤RF)(hRF:0≤RF)(haC:aC≤RC)(hRC:0≤RC)
    (hd:0≤d0)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hBF:∀c,¬passes CF (gaugeFrame gf V) c aF→
      ∀ e∈CF.closure c,CF.owns e≠c→
      chord (fitF c e.1*repairedReference CF (gaugeFrame gf V) aF fitF e*
        (fitF c (advance e.1 e.2))⁻¹)≤RF)
    (hBC:∀c,¬passes CC (gaugeFrame gc U) c aC→
      ∀ e∈CC.closure c,CC.owns e≠c→
      chord (fitC c e.1*repairedReference CC (gaugeFrame gc U) aC fitC e*
        (fitC c (advance e.1 e.2))⁻¹)≤RC)
    (hRoots:∀v:Site m,forest.root (fineCenter L hL hn v)=fineCenter L hL hn v):
    let p:=actualHeldNativeRepairPair L V U gf gc CF CC fitF fitC aF aC d0 χ forest
    (∀x j i,chord (plaquetteGroup p.Vstar x j i)≤4*RF) ∧
    (∀y j i,chord (plaquetteGroup p.Ustar y j i)≤4*RC) ∧
    (∀x j i,j≠i→chord (plaquetteGroup p.Vcolumn x j i)≤4*RC+8*d0) ∧
    (∀y j,chord (signedTransport p.Vcolumn (fineCenter L hL hn y)
      (List.replicate L (.inl j))*(p.Ustar (y,j))⁻¹)≤2*(L:ℝ)*d0):=by
  let Vs:=actualOccupiedReferenceField V gf CF aF fitF
  let Us:=actualOccupiedReferenceField U gc CC aC fitC
  let X:=repairedFine L Us V (actualAuxiliaryUndoFrame V forest) d0 χ
  change (∀x j i,chord (plaquetteGroup Vs x j i)≤4*RF) ∧
    (∀y j i,chord (plaquetteGroup Us y j i)≤4*RC) ∧
    (∀x j i,j≠i→chord (plaquetteGroup X x j i)≤4*RC+8*d0) ∧
    (∀y j,chord (signedTransport X (fineCenter L hL hn y)
      (List.replicate L (.inl j))*(Us (y,j))⁻¹)≤2*(L:ℝ)*d0)
  have hVs:∀x j i,chord (plaquetteGroup Vs x j i)≤4*RF:=fun x j i=>
    actualOccupiedReferenceFieldPlaquetteCap432 V gf CF aF RF fitF haF hRF hBF x j i
  have hUs:∀y j i,chord (plaquetteGroup Us y j i)≤4*RC:=fun y j i=>
    actualOccupiedReferenceFieldPlaquetteCap432 U gc CC aC RC fitC haC hRC hBC y j i
  refine ⟨hVs,hUs,?_,?_⟩
  · intro x j i hji
    exact repairedFinePlaquette L hn Us V (actualAuxiliaryUndoFrame V forest)
      (4*RC) d0 (by positivity) hd χ hχ (fun y j i _=>hUs y j i) x j i hji
  · intro y j
    exact repairedFineStraight L hL hn Us V (actualAuxiliaryUndoFrame V forest)
      d0 hd χ hχ y j (fun v=>actualAuxiliaryUndoFrame_root V forest _ (hRoots v))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOccupiedReferenceFieldPlaquetteCap432
#print axioms Step17Source.Occupied.Marked.actualOldHeldPairCompatibleCap432
