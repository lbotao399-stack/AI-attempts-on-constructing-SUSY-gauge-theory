import ActualOldLevelFlowCoordinateRowFromBlocks432

/-! Uniform fixed-weight original Short/Columns registration
to actual chosen LevelFlow map. The input bounds are on the
computed actual seed e_q and computed incoming blocks,
literal reference unit and true finite route. No free hCost. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeCharacter LatticeDag LatticeDag.Ordered
open LatticeDag.OneMap ReadingFit WeightTurn
namespace LevelFlow
variable {P:Programme}
variable (s:Region)(C:∀d i N,s d i N→Chart d)
variable (hGood:∀d i N,∀h:s d i N,(C d i N h).good)

structure ActualOldLevelFlowPhysicalPrice432 (d:ℕ)(v:Label):Prop where
  initial:∃A:ℝ,0≤A∧∀i N,∀h:s d i N,
    actualOldRowsCoordinateCap432 A (asRows d ((C d i N h).initial.e d v))
  blocks:∃A Z:ℝ,0≤A∧0≤Z∧∀i N,∀h:s d i N,∀U∈(C d i N h).route,
    (∀j:Index Unit d,‖U.ratio^order (jet j)‖≤Z)∧
    (∀i:Index Unit d,∀k l:Fin (size (field i)),
      ‖(Module.finBasis ℂ (Field (field i))).repr
        (mainBlock U.tests U.incoming (field i)
          (Module.finBasis ℂ (Field (field i)) l)) k‖≤A)∧
    (∀i j:Index Unit d,∀e:i≠j,∀hl:lower i j,
      ∀k:Fin (size (field i)),∀l:Fin (size (field j)),
      ‖(Module.finBasis ℂ (Field (field i))).repr
        (restBlock U.tests U.incoming (field j)
          (Module.finBasis ℂ (Field (field j)) l) (residual hl e)) k‖≤A)
  route:∃m:ℕ,∀i N,∀h:s d i N,(C d i N h).route.length≤m
  unit:∃S:ℝ,0≤S∧∀i N,∀h:s d i N,
    ‖((C d i N h).reference^4)⁻¹*(stretch (C d i N h).route)^4‖≤S

theorem actualOldLevelFlowPhysicalPrice_coord432
    (hPrice:∀d v,PureWeight d v→ActualOldLevelFlowPhysicalPrice432 s C d v):
    ∀d v,PureWeight d v→∃A:ℝ,0≤A∧∀i N,∀h:s d i N,
      ∀j:Index Unit d,∀k:Fin (size (field j)),
        ‖(Module.finBasis ℂ (Field (field j))).repr ((C d i N h).coefficients v j) k‖≤A:=by
  intro d v hv
  obtain ⟨hInit,hBlocks,hRoute,hUnit⟩:=hPrice d v hv
  obtain ⟨A,hA,hInit⟩:=hInit
  obtain ⟨B,Z,hB,hZ,hBlocks⟩:=hBlocks
  obtain ⟨m,hm⟩:=hRoute
  obtain ⟨S,hS,hUnit⟩:=hUnit
  let K:=max 1 (Z*B*actualOldLayerFixedCoordinateCeil432 d)
  have hK:1≤K:=le_max_left _ _
  refine ⟨S*K^m*A,by positivity,fun i N h=>?_⟩
  apply actualOldChartCoordinateCap432 (C d i N h) v hv A K S m hA hK hS
    (hInit i N h) _ (hm i N h) (hUnit i N h)
  intro U hU j k
  obtain ⟨hScale,hMain,hLower⟩:=hBlocks i N h U hU
  exact (actualOldLayerCoordinateRowFromBlocks432 U B Z hB hZ hScale hMain hLower j k).trans
    (le_max_right _ _)

variable (J B:Label→ₗ[ℂ]Raw)(hB:Lift B)
variable (Rlive:Renormalization P.tr)(zlive:ℕ→ℕ→Label→GoT.Test→ℂ)

/-- This is the chosen original actual R0, built once from the
literal native physical charts and true Short/Columns price.
No separate abstract hCost or aligned map. Other physical
source registrations still genuine, including existing Chart.good. -/
theorem actualOldLevelFlowPhysicalFieldsFromPrices432
    (hRelease:Release s)
    (hStamp:∀d i N,∀h:s d i N,(C d i N h).stamp=J)
    (hPrice:∀d v,PureWeight d v→ActualOldLevelFlowPhysicalPrice432 s C d v)
    (D:BoundsSplit.Notes P.tr):
    ∃ o:Ordered.Fields P,
      o.R=Rlive ∧ o.z=zlive ∧ o.z0=meanO (atZero o.R0) ∧
      fam o.R0=combine (switched s (actualOldPhysicalChartColumns432 s C) B) ∧
      Supplied o.R0 ∧ NullTwist.exteriorTest o.R0 D.G:=
  actualOldBuildPhysicalLevelFlowFields_turn432 s C hGood B hB Rlive zlive hRelease
    (actualOldLevelFlowChartCoeffCost432 (tr:=P.tr) s C J hGood hStamp
      (actualOldLevelFlowPhysicalPrice_coord432 s C hPrice)) D

end LevelFlow
