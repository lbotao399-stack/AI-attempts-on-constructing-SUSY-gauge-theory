import TargetProductReadings.Boxes

/-! An alternating sum of corners recovers the pure tensor of the differences. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ}

def corner (u v : Factors k) (s : Finset (Fin k)) : Factors k :=
  fun i => if i ∈ s then v i else u i

theorem corner_eq (u v : Factors k) (s : Finset (Fin k)) (y : Sites k) :
    Boundary.tensor (corner u v s) y =
      (∏ i ∈ Finset.univ \ s, u i (y i)) * ∏ i ∈ s, v i (y i) := by
  have hf : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  have hg : Finset.univ.filter (fun i => i ∉ s) = Finset.univ \ s := by ext; simp
  change (∏ i, (if i ∈ s then v i else u i) (y i)) = _
  have he (i : Fin k) : (if i ∈ s then v i else u i) (y i) =
      if i ∈ s then v i (y i) else u i (y i) := by split <;> rfl
  simp only [he,Finset.prod_ite,hf,hg,mul_comm]

theorem corners (u v : Factors k) :
    Boundary.tensor (u - v) = ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
      ((-1 : ℂ) ^ s.card) • Boundary.tensor (corner u v s) := by
  ext1 y
  change (∏ i, (u i - v i) (y i)) = _
  simp only [sub_apply,Finset.prod_sub,sum_apply,
    smul_apply,smul_eq_mul,corner_eq,mul_assoc]

theorem corner_bound (A : TestSpace (Sites k) →ₗ[ℂ] ℂ) (u v : Factors k)
    {C : ℝ} (h : ∀ s, ‖A (Boundary.tensor (corner u v s))‖ ≤ C) :
    ‖A (Boundary.tensor (u - v))‖ ≤ (2:ℝ)^k * C := by
  rw [corners,map_sum]
  refine (norm_sum_le _ _).trans ?_
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)).powerset)
    (fun s _ => show ‖A (((-1 : ℂ) ^ s.card) • Boundary.tensor (corner u v s))‖ ≤ C by
      simpa only [map_smul,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using h s)
  simpa [Finset.card_powerset] using ht

end
end TargetReconstruction.UniformOrder
