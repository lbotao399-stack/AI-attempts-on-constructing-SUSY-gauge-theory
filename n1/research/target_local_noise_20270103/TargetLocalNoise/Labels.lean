import TargetLocalNoise.Extract

/-! Absolute summation at one prescribed label. The prices apply before any regrouping by sites or masks. -/

namespace TargetLocalNoise
noncomputable section
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℂ} {u : ℝ}
variable {ι : Type*} {R : ι → E → ℂ} {w : ι → ℝ} {s : Finset ι}

theorem Priced.sum (h : ∀ i ∈ s, Priced (R i) (w i)) :
    Priced (∑ i ∈ s, R i) (∑ i ∈ s, w i) := by
  refine ⟨?_,fun k hk x hx => ?_⟩
  · rw [show (∑ i ∈ s, R i) = fun x => ∑ i ∈ s, R i x from by ext; rw [Finset.sum_apply]]
    exact ContDiffOn.sum fun i hi => (h i hi).1
  have e := mem_closedBall_zero_iff.mpr hx
  rw [iteratedFDerivWithin_sum_apply (physical_domain E) e
    (fun i hi => ((h i hi).1 x e).of_le (by exact_mod_cast hk))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).2 _ hk _ hx)

theorem Priced.weight (h : Priced F u) (c : ℂ) : Priced (c • F) (‖c‖*u) := by
  refine ⟨contDiffOn_const.smul h.1,fun k hk x hx => ?_⟩
  have e := mem_closedBall_zero_iff.mpr hx
  have hf : ContDiffWithinAt ℝ k F (closedBall 0 1) x :=
    (h.1 x e).of_le (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_const_smul_apply hf (physical_domain E) e,norm_smul]
  exact mul_le_mul_of_nonneg_left (h.2 _ hk _ hx) (norm_nonneg _)

theorem Priced.enlarge {v : ℝ} (h : Priced F u) (hu : u ≤ v) :
    Priced F v := ⟨h.1,fun k hk x hx => (h.2 k hk x hx).trans hu⟩

theorem label {c : ι → ℂ} {H : ℝ} (h : ∀ i ∈ s, Priced (R i) (w i))
    (hp : ∑ i ∈ s, ‖c i‖*w i ≤ H) :
    ‖∑ i ∈ s, c i * R i 0‖ ≤ H ∧ Priced (∑ i ∈ s, c i • centered (R i)) H ∧
      ∀ χ : ι → E → ℂ, ∀ x, ∀ p : ι → ℝ, (∀ i ∈ s, ‖1-χ i x‖ ≤ p i) →
        ‖∑ i ∈ s, c i * ((1-χ i x) * R i 0)‖ ≤ ∑ i ∈ s, ‖c i‖ * (p i * w i) := by
  refine ⟨(norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans hp),
    (Priced.sum fun i hi => (h i hi).center.weight (c i)).enlarge hp,fun χ x p hχ => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h i hi).scalar (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hχ i hi) (h i hi).scalar (norm_nonneg _) ((norm_nonneg _).trans (hχ i hi)))
      (norm_nonneg _)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.Priced.sum
#print axioms TargetLocalNoise.Priced.weight
#print axioms TargetLocalNoise.Priced.enlarge
#print axioms TargetLocalNoise.label
