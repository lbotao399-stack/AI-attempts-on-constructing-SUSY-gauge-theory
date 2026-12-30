import OddSup

/-!
# Weak convergence of the field on shrinking test tails
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance

theorem weak_cut (d : Data T) (W : T.L) (χ g : Test) (c : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (w v : T.U.smooth) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a : ℝ, ∀ ha : 0 < a, a ≤ 1 →
      ‖⟪(w : T.H),(T.field W (g - cut χ g a ha) v : T.H)⟫_ℂ‖ ≤ a * L := by
  obtain ⟨N,z⟩ := d.field_bound W
  obtain ⟨C,S,h⟩ := z 0
  obtain ⟨K,k,b⟩ := sup_bound χ g c S
  have r : 0 ≤ p T (0+N) v := norm_nonneg _
  refine ⟨‖(w : T.H)‖ * (|C| * K * p T (0+N) v),by positivity,fun a ha up => ?_⟩
  let f := g - cut χ g a ha
  let m := S.sup (schwartzSeminormFamily ℂ E4 ℂ) f
  have i : p T 0 (T.field W f v) ≤ C * m * p T (0+N) v := h f v
  rw [p0] at i
  have e : C * m ≤ |C| * (a * K) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left (b a ha up) (abs_nonneg _))
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (i.trans (mul_le_mul_of_nonneg_right e r)) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

#print axioms OddLocal.weak_cut
end OddLocal
