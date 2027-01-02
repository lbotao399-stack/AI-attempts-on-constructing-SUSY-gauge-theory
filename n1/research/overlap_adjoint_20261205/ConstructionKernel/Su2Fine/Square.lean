import Su2Fine.Support
import Su2Block.Internal

/-! Swapping two adjacent internal steps costs one physical face. Common left and right transports leave the estimate volume independent. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem ad_left (P A B : SU2) :
    ‖adMatrix (P*A) - adMatrix (P*B)‖ ≤ ‖adMatrix A - adMatrix B‖ := by
  rw [adjoint_mul,adjoint_mul,← mul_sub]
  exact (norm_mul_le _ _).trans_eq (by
    rw [ActualU1MatrixSpectralU01.unitary_norm _ (adjoint_unitaryL P),one_mul])

theorem ad_right (P A B : SU2) :
    ‖adMatrix (A*P) - adMatrix (B*P)‖ ≤ ‖adMatrix A - adMatrix B‖ := by
  rw [adjoint_mul,adjoint_mul,← sub_mul]
  exact (norm_mul_le _ _).trans_eq (by
    rw [ActualU1MatrixSpectralU01.unitary_norm _ (adjoint_unitaryL P),mul_one])

variable [NeZero n] {β : ℝ} {U : Config n}

theorem next_face (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (x : Site n) {μ ν : Fin 4} (hμν : μ < ν) (P R : SU2) {d : ℝ}
    (hP : ‖adMatrix (P * U (x,μ)) - adMatrix R‖ ≤ d) :
    ‖adMatrix (P * U (x,ν) * U (advance x ν,μ)) -
      adMatrix (R * U (advance x μ,ν))‖ ≤ d + 1/60 := by
  rw [add_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (adMatrix (P * U (x,μ) * U (advance x μ,ν))) _).trans
  refine add_le_add ?_ ((ad_right _ _ _).trans hP)
  rw [norm_sub_rev,mul_assoc P,mul_assoc P]
  exact (ad_left _ _ _).trans (face_compare h x _ _ hμν)

theorem inside (x : Site n) (u : Site 3) (μ : Fin 4) (hu : coord u μ ≠ 2) :
    advance (cells n (x,u)) μ = cells n (x,advance u μ) ∧
      spinSeam (cells n (x,u)) μ = 1 := by
  have ht : (coord u μ).val + 1 = (coord u μ + 1).val := by
    generalize coord u μ = i at *
    fin_cases i <;> first | rfl | exact (hu rfl).elim
  constructor
  · apply coord_ext
    intro ν
    rw [coord_step,cell_coord,cell_coord,coord_step]
    by_cases h : μ = ν
    · subst ν
      rw [if_pos rfl,if_pos rfl,fin_internal _ _ _ ht]
    rw [if_neg h,if_neg h]
  rw [spinSeam,cell_coord,finProdFinEquiv_apply_val,if_neg]
  dsimp
  omega

end XuGap.Su2Construction.Fine
end
