import ActualHeatExcitationTensors
import ActualPairScalar

/-! Bind the fixed-regular row estimate to the literal doubled fine
target with its actual coarse fermionLinks, selected AP seam and
original native linked source. No repair/link law substituted. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat
open Paper Matrix NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Step18Aux.Heat (Hlinked linked_h_reindex)
open XuGap.ActualFiniteSU2OverlapU01 (Op)
variable {N:ℕ+} (U:Paper.GaugeField (N*2))

def linkedAbs : Op N.val :=
  Hlinked N U*XuGap.ActualFiniteSU2OverlapU01.polarity (Hlinked N U)
def linkedT (u:ℝ) : Op N.val :=
  exp (((-2*u:ℝ):ℂ)•linkedAbs U)
def linkedCreator (u:ℝ) : Op N.val := (1-occupiedLinked N U)*linkedT U u*J N
def linkedRemover (u:ℝ) : Op N.val := star (occupiedLinked N U*linkedT U u*J N)

theorem linkedAbs_reindex :
    reindexOp N (targetCut N) (linkedAbs U)=
      actualAbs (targetCut N) (Paper.fermionLinks U) := by
  unfold linkedAbs actualAbs
  rw [map_mul,polarity_equal,linked_h_reindex]
  rfl

theorem linkedT_reindex (u:ℝ) :
    reindexOp N (targetCut N) (linkedT U u)=
      damping (targetCut N) (Paper.fermionLinks U) u := by
  letI : NormedAlgebra ℚ (Op N.val) := NormedAlgebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (FieldOp N) := NormedAlgebra.restrictScalars ℚ ℝ _
  let e := (reindexOp N (targetCut N)).toLinearEquiv.toContinuousLinearEquiv
  have hc : Continuous (reindexOp N (targetCut N) : Op N.val→FieldOp N) := e.continuous
  unfold linkedT damping
  rw [NormedSpace.map_exp _ hc,reindex_real_smul,linkedAbs_reindex]

theorem linkedCreator_reindex (u:ℝ) :
    reindexOp N (targetCut N) (linkedCreator U u)=
      creationTensor (targetCut N) (Paper.fermionLinks U) u := by
  unfold linkedCreator creationTensor minusDamping actualQ actualPi
  rw [map_mul,map_mul,map_sub,map_one,occupied_reindex,linkedT_reindex,reindex_J]
  rfl

theorem linkedRemover_reindex (u:ℝ) :
    reindexOp N (targetCut N) (linkedRemover U u)=
      removalTensor (targetCut N) (Paper.fermionLinks U) u := by
  unfold linkedRemover removalTensor plusDamping actualPi
  rw [reindex_star,map_mul,map_mul,occupied_reindex,linkedT_reindex,reindex_J]
  rfl

/-- The original positive fine gauge product supplies the regularity
premise on its support. Exact native D_u tensor coefficients transported
to the owner's actual coarse physical index carry the uniform local
row and column costs. -/
theorem actual_fine_heat_tensor_locality (β:ℝ) {c:Paper.SU2→ℝ} (hc:Paper.IsCutoff c)
    (hw:Paper.wilsonWeight β c U≠0) {u:ℝ} (hu:0≤u) :
    RowBound localRate (tensorCost*Real.exp (-u/2))
      (reindexOp N (targetCut N) (linkedCreator U u)) ∧
    ColBound localRate (tensorCost*Real.exp (-u/2))
      (reindexOp N (targetCut N) (linkedCreator U u)) ∧
    RowBound localRate (tensorCost*Real.exp (-u/2))
      (reindexOp N (targetCut N) (linkedRemover U u)) ∧
    ColBound localRate (tensorCost*Real.exp (-u/2))
      (reindexOp N (targetCut N) (linkedRemover U u)) := by
  rw [linkedCreator_reindex,linkedRemover_reindex]
  exact actual_excitation_tensor_locality _ _ ((Paper.wilsonFamily N β hc).regular U hw) hu

#print axioms linkedAbs_reindex
#print axioms linkedT_reindex
#print axioms linkedCreator_reindex
#print axioms linkedRemover_reindex
#print axioms actual_fine_heat_tensor_locality
end Step18Aux.LocalHeat
