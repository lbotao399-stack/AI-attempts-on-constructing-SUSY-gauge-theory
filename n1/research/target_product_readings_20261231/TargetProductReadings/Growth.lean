import TargetUniformOrder.Moment

/-! Polynomial majorants for seminorms and finite sums. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {E : Type} [NormedAddCommGroup E]
  {f g : E → ℝ}

def Grows (f : E → ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ ξ, f ξ ≤ C * weight p ξ

theorem Grows.dom (hg : Grows g) (h : ∀ ξ, f ξ ≤ g ξ) : Grows f := by
  obtain ⟨C,p,hC,H⟩ := hg
  exact ⟨C,p,hC,fun ξ => (h ξ).trans (H ξ)⟩

theorem grows_const (c : ℝ) : Grows (fun _ : E => c) :=
  ⟨|c|,0,abs_nonneg _,fun ξ => by simpa only [weight,pow_zero,mul_one] using le_abs_self c⟩

theorem Grows.add (hf : Grows f) (hg : Grows g) :
    Grows (fun ξ => f ξ + g ξ) := by
  obtain ⟨C,p,hC,F⟩ := hf
  obtain ⟨B,q,hB,G⟩ := hg
  refine ⟨C+B,max p q,by positivity,fun ξ => ?_⟩
  rw [add_mul]
  refine (add_le_add (F ξ) (G ξ)).trans ?_
  unfold weight
  have h : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left _ _)) hC)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_right _ _)) hB)

theorem Grows.mul (hf : Grows f) (hg : Grows g) (h : ∀ ξ, 0 ≤ g ξ) :
    Grows (fun ξ => f ξ * g ξ) := by
  obtain ⟨C,p,hC,F⟩ := hf
  obtain ⟨B,q,hB,G⟩ := hg
  refine ⟨C*B,p+q,by positivity,fun ξ => ?_⟩
  rw [weight,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (F ξ) (G ξ) (h ξ) (by positivity)

theorem Grows.pow (hf : Grows f) (h : ∀ ξ, 0 ≤ f ξ) (n : ℕ) :
    Grows (fun ξ => f ξ ^ n) := by
  induction n with
  | zero => simpa using (grows_const (E := E) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf h

theorem grows_sum {ι : Type} (s : Finset ι) {F : ι → E → ℝ}
    (h : ∀ i ∈ s, Grows (F i)) : Grows (fun ξ => ∑ i ∈ s, F i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (grows_const (E := E) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end
end TargetReconstruction.UniformOrder
