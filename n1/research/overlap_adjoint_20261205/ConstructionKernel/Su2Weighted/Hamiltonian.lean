import Su2Weighted.Slope

/-! The Wilson operator as an affine function of independent forward and reverse transports. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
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

variable [NeZero n]

def kernel (P R : Fin 4 → Op n) : Op n :=
  chir * (-1 + ∑ μ, ((1 - (1/2:ℂ) • (P μ + R μ)) +
    liftSpin (gammaSpin μ) * ((1/2:ℂ) • (P μ - R μ))))

theorem kernel_actual (U : Config n) :
    kernel (shift U) (fun μ => star (shift U μ)) = wilsonH U := rfl

omit [NeZero n] in
theorem kernel_weight (f : Site n → ℝ) (P R : Fin 4 → Op n) :
    weight (slots f) (slots f) (kernel P R) =
      kernel (fun μ => weight (slots f) (slots f) (P μ))
        (fun μ => weight (slots f) (slots f) (R μ)) := by
  simp only [kernel,chir,compose (slots f) (slots f) (slots f),spin,map_add,map_neg,
    identity,map_sum,map_sub,map_smul]

theorem gamma (μ : Fin 4) : ‖liftSpin (n:=n) (gammaSpin μ)‖ = 1 := by
  apply ActualU1MatrixSpectralU01.unitary_norm
  rw [liftSpin_star,gamma_star,liftSpin_mul,gamma_sq,liftSpin_one]

omit [NeZero n] in
theorem half_pm (A B X Y : Op n) {r : ℝ} (hA : ‖A-X‖ ≤ r) (hB : ‖B-Y‖ ≤ r) :
    ‖(1/2:ℂ) • (A+B) - (1/2:ℂ) • (X+Y)‖ ≤ r ∧
    ‖(1/2:ℂ) • (A-B) - (1/2:ℂ) • (X-Y)‖ ≤ r := by
  rw [← smul_sub,← smul_sub,show A+B-(X+Y) = A-X+(B-Y) by abel,
    show A-B-(X-Y) = A-X-(B-Y) by abel,norm_smul,norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  constructor
  · linarith [norm_add_le (A-X) (B-Y)]
  linarith [norm_sub_le (A-X) (B-Y)]

theorem kernel_change (P R X Y : Fin 4 → Op n) {r : ℝ}
    (hp : ∀ μ, ‖P μ - X μ‖ ≤ r) (hr : ∀ μ, ‖R μ - Y μ‖ ≤ r) :
    ‖kernel P R - kernel X Y‖ ≤ 8*r := by
  rw [kernel,kernel,← mul_sub,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply (norm_mul_le _ _).trans
  rw [grading_norm,one_mul]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ : Fin 4, (r+r))
  · apply Finset.sum_le_sum
    intro μ _
    obtain ⟨h₁,h₂⟩ := half_pm _ _ _ _ (hp μ) (hr μ)
    rw [add_sub_add_comm,sub_sub_sub_cancel_left,← mul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_sub_rev]
    exact add_le_add h₁ ((norm_mul_le _ _).trans (by rw [gamma,one_mul]; exact h₂))
  simp
  linarith

theorem wilson_change (U : Config n) {f : Site n → ℝ} {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (hf : Slope t f) :
    ‖weight (slots f) (slots f) (wilsonH U) - wilsonH U‖ ≤ 16*t := by
  rw [← kernel_actual,kernel_weight]
  exact (kernel_change _ _ _ _ (fun μ => hop U μ h₀ h₁ hf)
    (fun μ => return_hop U μ h₀ h₁ hf)).trans_eq (by ring)

end XuGap.Su2Construction.Weighted
end
