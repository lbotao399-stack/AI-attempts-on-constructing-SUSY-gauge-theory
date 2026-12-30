import ParityRank.Draw

/-! The native interval projection and the bound at its lower edge, including equality. -/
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

omit [Fintype α] [DecidableEq α] in
theorem Draw.mid_self (u v : ℝ) : (p.mid u v)ᴴ = p.mid u v := diagonal_real _ _

omit [Fintype α] [DecidableEq α] in
theorem Draw.mid_proj (u v : ℝ) : p.mid u v * p.mid u v = p.mid u v := by
  unfold mid masks
  let f := interval u v ∘ level p.U
  change PairObserver.diagonal (native p.U) f * (∑ i, (f i : ℂ) • (native p.U).P i) =
    ∑ i, (f i : ℂ) • (native p.U).P i
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,diagonal_right]
  simp only [f,Function.comp_apply,interval]
  split <;> simp

omit [Fintype α] [DecidableEq α] in
theorem Draw.mid_upper (ha : gaugeDensity β p.U ≠ 0) (hm : 0 < m)
    (hu : 0 < u) (v : ℝ) :
    PairObserver.Cut (native p.U) (p.K m) (p.mid u v) u⁻¹ := by
  apply sea_cut ha hm (inv_pos.mpr hu).le
  · intro i
    simp only [Function.comp_apply,interval]
    split <;> simp
  · intro i
    simp only [Function.comp_apply,interval]
    split <;> simp
  · intro i
    simp only [Function.comp_apply,interval]
    split
    next h => rw [← div_eq_inv_mul,one_le_div hu]; exact h.1
    exact mul_nonneg (inv_pos.mpr hu).le (fine_height _ _)

#print axioms ParityRank.Draw.mid_self
#print axioms ParityRank.Draw.mid_proj
#print axioms ParityRank.Draw.mid_upper

end ParityRank
end
