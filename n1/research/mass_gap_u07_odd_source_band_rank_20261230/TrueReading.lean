import ParityRank.InverseError
import ParityRank.Middle

/-! Restriction to the actual interval needs no term involving the number of fine eigenvalues. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver MeasureTheory
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n] {α : Type} [Fintype α] [DecidableEq α]
  {β m u v j : ℝ} {h r : ℕ} {μ : ℂ}
variable (p : Draw n α h) {τ s : ℝ}
variable (ha : gaugeDensity β p.U ≠ 0) (hm : 0 < m)

include ha
omit [Fintype α] [DecidableEq α] in
theorem Draw.mid_commute (u v : ℝ) : p.mid u v * overlap p.U = overlap p.U * p.mid u v :=
  multiplier (native p.U) _ (fun i => fine_commute ha i.val) _

omit [Fintype α] [DecidableEq α] in
theorem Draw.mid_kinetic (u : ℝ) (hv : 0 ≤ v) : ‖overlap p.U * p.mid u v‖ ≤ v := by
  rw [← p.mid_commute ha]
  apply operator_test _ hv
  intro x
  have hn : ∀ i, 0 ≤ (interval u v ∘ level p.U) i := by
    intro i
    simp only [Function.comp_apply,interval]
    split <;> simp
  rw [compose,mid,masks,diagonal_norm (native p.U) _ hn,← (native p.U).pythagoras x,mul_sum]
  apply sum_le_sum
  intro i _
  have hc : (native p.U).P i * overlap p.U = overlap p.U * (native p.U).P i :=
    fine_commute ha i.val
  rw [← compose,hc,compose,actual_kinetic,← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (mul_nonneg (hn i) (fine_height _ _))
  simp only [Function.comp_apply,interval]
  split
  next h => rw [one_mul]; exact h.2.le
  rwa [zero_mul]

variable {γ : Type} [Fintype γ] (W A : Matrix γ (Slot n) ℂ)
include hm

omit [Fintype α] [DecidableEq α] in
theorem Draw.mid_cost (hu : 0 < u) (hv : 0 ≤ v) (hs : v ≤ 1/2) (ht : m ≤ 1) :
    ‖W * p.mid u v‖ ≤ ‖A‖ + ‖(W-A)*p.K m‖ * (m+2*v) := by
  have e := center_left β m p.U ha hm
  rw [fine_mass p.U m] at e
  have hn := (p.mid_upper ha hm hu v).high
  conv_lhs => rw [show W = A + (W-A) by abel,Matrix.add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn))
    (inverse_cost e (p.mid_proj u v) (p.mid_commute ha u v) hn hm.le ht
      (p.mid_kinetic ha u hv) hs _))

#print axioms ParityRank.Draw.mid_commute
#print axioms ParityRank.Draw.mid_kinetic
#print axioms ParityRank.Draw.mid_cost

end ParityRank
end
