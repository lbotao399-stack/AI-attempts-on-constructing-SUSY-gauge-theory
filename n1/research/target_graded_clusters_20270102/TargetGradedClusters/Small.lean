import TargetGradedClusters.Lipschitz

/-! A bound at arbitrary diameter needs no motion. It covers singleton words, repeated centers and the entire bounded region. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {w : J → ℝ} {K L : ℝ} {F G : Table J}
variable [Fintype J]
def passive (J : Type*) [Fintype J] (K : ℝ) :=
  budget J (max K 1) (Fintype.card J) * (max K 1 + 1)

theorem bounded (q : ∀ i, 0 ≤ w i) (f : F ∅ = 1) (h : Bound w K F) :
    Bound w (passive J K) (connected p F) := by
  let A := max K 1
  have a : 1 ≤ A := le_max_right _ _
  have u : Bound w 1 unitTable := Bound.unit q
  have d : Bound w (A + 1) (F - unitTable) := by
    intro s
    rw [Pi.sub_apply,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((h.raise q (le_max_left _ _)) s) (u s))
  have z : unitTable (J:=J) ∅ = 1 := by simp [unitTable]
  have l (n : ℕ) : series p (unitTable : Table J) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [series,ih,sub_self,power]
      have e (T : Table J) : conv p 0 T = 0 := by funext s; simp [conv]
      rw [e,smul_zero,add_zero]
  have e := series_diff p q (zero_le_one.trans a) (by linarith : 0 ≤ A + 1)
    f z (h.raise q (le_max_left _ _)) (u.raise q a) d (Fintype.card J)
  rwa [l,sub_zero] at e

theorem passive_nonneg (J : Type*) [Fintype J] (K : ℝ) : 0 ≤ passive J K := by
  have a := cost_nonneg J
  have b : 0 ≤ max K 1 := zero_le_one.trans (le_max_right _ _)
  unfold passive budget
  apply mul_nonneg _ (by positivity)
  refine sum_nonneg fun i _ => ?_
  unfold block
  positivity

end
end TargetGradedClusters

#print axioms TargetGradedClusters.passive
#print axioms TargetGradedClusters.bounded
#print axioms TargetGradedClusters.passive_nonneg
