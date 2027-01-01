import ActualOldNativeA0UniformRootPrice432

/-! Original physical lifted A0 coefficient across one full coarse
cell. The exact alias phase supplies the shift of the same Fourier
index, not a new coefficient or finite period shortest representative. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

def actualOldNativeA0LiftCoeff432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (r z:LiftVector)(i j:Fin 4):ℝ:=
  actualPhysicalFourierCoefficient (actualOrdinaryCellSymbol step.L
    (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l) r) z i j

theorem actualOldNativeA0LiftCoeffCoarseShift432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (r z:LiftVector)(μ:Fin 4)(i j:Fin 4):
    actualOldNativeA0LiftCoeff432 S step (r+Pi.single μ (step.L:ℤ)) z i j=
      actualOldNativeA0LiftCoeff432 S step r (z-Pi.single μ (1:ℤ)) i j:=by
  unfold actualOldNativeA0LiftCoeff432 actualPhysicalFourierCoefficient
  congr 2
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  rw [←actualOldNativeA0PhysicalCellRestrict432,←actualOldNativeA0PhysicalCellRestrict432,
    actualOldA0CellSymbolCoarseShift432,Matrix.smul_apply,smul_eq_mul]
  have he:dotLift p (z-Pi.single μ (1:ℤ))=dotLift p z-p μ:=by
    unfold dotLift
    simp only [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single μ]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  push_cast
  rw [he]
  push_cast
  have hh:Complex.exp (-Complex.I*(dotLift p z:ℂ))*Complex.exp (Complex.I*(p μ:ℂ))=
      Complex.exp (-Complex.I*((dotLift p z:ℂ)-(p μ:ℂ))):=by
    rw [←Complex.exp_add]
    congr 1
    ring
  rw [←mul_assoc,hh]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0LiftCoeffCoarseShift432
