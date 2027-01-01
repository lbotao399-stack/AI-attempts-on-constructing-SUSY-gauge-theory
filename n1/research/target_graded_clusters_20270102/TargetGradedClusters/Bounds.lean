import TargetGradedClusters.Factor

/-! Weighted coefficient estimates allow arbitrary zero seminorms. They never divide by the product of test sizes. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {w : J → ℝ} {K L : ℝ} {F G : Table J}
def Bound (w : J → ℝ) (K : ℝ) (F : Table J) : Prop :=
  ∀ s, ‖F s‖ ≤ K * ∏ i ∈ s, w i

omit [LinearOrder J] in
theorem Bound.raise (h : Bound w K F) (q : ∀ i, 0 ≤ w i) (e : K ≤ L) : Bound w L F :=
  fun s => (h s).trans (mul_le_mul_of_nonneg_right e (prod_nonneg fun i _ => q i))

omit [LinearOrder J] in
theorem Bound.add (h : Bound w K F) (k : Bound w L G) : Bound w (K+L) (F+G) := by
  intro s
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h s) (k s))

omit [LinearOrder J] in
theorem Bound.scale (h : Bound w K F) (z : ℂ) : Bound w (‖z‖*K) (z • F) := by
  intro s
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s) (norm_nonneg _)

omit [LinearOrder J] in
theorem Bound.zero (w : J → ℝ) : Bound w 0 0 := by intro s; simp

theorem Bound.unit (q : ∀ i, 0 ≤ w i) : Bound w 1 unitTable := by
  intro s
  by_cases e : s = ∅
  · simp [unitTable,e]
  simpa [unitTable,e] using (prod_nonneg fun i (_ : i ∈ s) => q i)

theorem Bound.cut (h : Bound w K F) (e : F ∅ = 1) : Bound w K (F-unitTable) := by
  intro s
  by_cases b : s = ∅
  · subst s
    simpa [unitTable,e] using (norm_nonneg _).trans (h ∅)
  simpa [unitTable,b] using h s

theorem Bound.split (h : Bound w K F) (A : Finset J) : Bound w (K*K) (splitValue p A F) := by
  intro s
  have e : (∏ i ∈ s ∩ A, w i) * (∏ i ∈ s \ A, w i) = ∏ i ∈ s, w i := by
    rw [← prod_union (disjoint_left.mpr (by
      exact fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2))]
    congr 1
    ext i
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  rw [splitValue,norm_mul,norm_mul,shuffle_abs,one_mul,← e,mul_mul_mul_comm]
  exact mul_le_mul (h _) (h _) (norm_nonneg _) ((norm_nonneg _).trans (h _))

end
end TargetGradedClusters

#print axioms TargetGradedClusters.Bound
#print axioms TargetGradedClusters.Bound.raise
#print axioms TargetGradedClusters.Bound.add
#print axioms TargetGradedClusters.Bound.scale
#print axioms TargetGradedClusters.Bound.zero
#print axioms TargetGradedClusters.Bound.unit
#print axioms TargetGradedClusters.Bound.cut
#print axioms TargetGradedClusters.Bound.split
