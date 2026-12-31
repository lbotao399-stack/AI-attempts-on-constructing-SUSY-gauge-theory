import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! A derivative bound through fixed order, including order zero. Currying does not spend a rate. Applying a varying linear map adds the two rates. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {A B P Q : ℝ}

def priced (K : ℕ) (x : E) (A P : ℝ) (f : E → F) : Prop :=
  ContDiff ℝ K f ∧ ∀ m, m ≤ K → ‖iteratedFDeriv ℝ m f x‖ ≤ A^m * P

theorem constant (K : ℕ) (x : E) (a : F) : priced K x 0 ‖a‖ (fun _ => a) := by
  refine ⟨contDiff_const,fun m _ => ?_⟩
  by_cases e : m = 0
  · subst m
    simp [norm_iteratedFDeriv_zero]
  simp [iteratedFDeriv_const_of_ne e,zero_pow e]

theorem priced.isometry {f : E → F} (hf : priced K x A P f) (L : F ≃ₗᵢ[ℝ] G) :
    priced K x A P (L ∘ f) := by
  refine ⟨L.contDiff.comp hf.1,fun m hm => ?_⟩
  rw [L.norm_iteratedFDeriv_comp_left]
  exact hf.2 m hm

theorem priced.apply {f : E → F →L[ℝ] G} {g : E → F} (hf : priced K x A P f)
    (hg : priced K x B Q g) : priced K x (A+B) (P*Q) (fun u => f u (g u)) := by
  refine ⟨hf.1.clm_apply hg.1,fun m hm => ?_⟩
  have hn : (m : WithTop ℕ∞) ≤ K := by exact_mod_cast hm
  refine (norm_iteratedFDeriv_clm_apply hf.1 hg.1 x hn).trans ?_
  rw [add_pow,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := hf.2 i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm)
  have g' := hg.2 (m-i) ((Nat.sub_le _ _).trans hm)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (m.choose i))) g'
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans h))).trans_eq
    (by ring)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.priced
#print axioms XuGap.WickJets.constant
#print axioms XuGap.WickJets.priced.isometry
#print axioms XuGap.WickJets.priced.apply
