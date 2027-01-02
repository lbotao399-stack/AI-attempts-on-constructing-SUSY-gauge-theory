import Su2Network.Polynomial

/-! Lift every real chart point to actual fundamental SU(2) links. The half factor is fixed by the original adjoint action. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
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

/-- In dimension two the adjugate is complex linear. -/
def adjugateTwo : Mat2 →ₗ[ℂ] Mat2 where
  toFun A := A.adjugate
  map_add' A B := by
    rw [Matrix.adjugate_fin_two,Matrix.adjugate_fin_two,Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r A := by
    rw [Matrix.adjugate_fin_two,Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem adjugate_exp (A : Mat2) :
    (NormedSpace.exp ℂ A).adjugate = NormedSpace.exp ℂ A.adjugate := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A).mapL adjugateTwo.toContinuousLinearMap
  have he : ∀ k : ℕ, adjugateTwo.toContinuousLinearMap (A^k) = A.adjugate^k :=
    fun k => Matrix.adjugate_pow A k
  simp only [map_smul,he] at h
  exact h.unique (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A.adjugate)

theorem det_exp_two (A : Mat2) (ha : A.trace = 0) : (NormedSpace.exp ℂ A).det = 1 := by
  have hh : A.adjugate = -A := by
    rw [Matrix.adjugate_fin_two]
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply] at ha
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | exact eq_neg_of_add_eq_zero_left ha | exact eq_neg_of_add_eq_zero_right ha
  have he := Matrix.mul_adjugate (NormedSpace.exp ℂ A)
  rw [adjugate_exp,hh,← Matrix.exp_add_of_commute ℂ _ _ ((Commute.refl _).neg_right),
    add_neg_cancel,NormedSpace.exp_zero] at he
  simpa using congrArg (fun B : Mat2 => B 0 0) he.symm

theorem exp_skew (A : Mat2) (ha : Aᴴ = -A) :
    (NormedSpace.exp ℂ A)ᴴ = NormedSpace.exp ℂ (-A) := by
  rw [← Matrix.exp_conjTranspose,ha]

theorem exp_unitary (A : Mat2) (ha : Aᴴ = -A) :
    NormedSpace.exp ℂ A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  constructor
  · change (NormedSpace.exp ℂ A)ᴴ * NormedSpace.exp ℂ A = 1
    rw [exp_skew _ ha,← Matrix.exp_add_of_commute ℂ _ _ ((Commute.refl _).neg_left),
      neg_add_cancel,NormedSpace.exp_zero]
  change NormedSpace.exp ℂ A * (NormedSpace.exp ℂ A)ᴴ = 1
  rw [exp_skew _ ha,← Matrix.exp_add_of_commute ℂ _ _ ((Commute.refl _).neg_right),
    add_neg_cancel,NormedSpace.exp_zero]

def fundamentalAxis (z : Fin 3 → ℂ) : Mat2 :=
  ∑ i, z i • ((1/2:ℂ) • colorBasis i)

theorem fundamental_trace (z : Fin 3 → ℂ) : (fundamentalAxis z).trace = 0 := by
  simp [fundamentalAxis,Matrix.trace_sum,Matrix.trace_smul,colorBasis_trace]

theorem fundamental_skew (t : Fin 3 → ℝ) :
    (fundamentalAxis (fun i => t i))ᴴ = -fundamentalAxis (fun i => t i) := by
  change star (fundamentalAxis (fun i => t i)) = _
  simp [fundamentalAxis,star_sum,star_smul,colorBasis_skew,Finset.sum_neg_distrib]

def chartSU2 (t : Fin 3 → ℝ) : SU2 :=
  ⟨⟨NormedSpace.exp ℂ (fundamentalAxis (fun i => t i)),exp_unitary _ (fundamental_skew t)⟩,
    det_exp_two _ (fundamental_trace _)⟩

end XuGap.Su2Construction.Network
end
