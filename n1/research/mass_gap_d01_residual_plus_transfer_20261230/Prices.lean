import MassLift.Ordered
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Ordered subtraction with one volume payment, including any zero factors. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {α : Type*} {F : List α → List α → ℂ} {e : α → ℂ}

theorem Translation.weighted (hF : Translation F e)
    (t u : List α) (A : α → ℝ) (η : ℝ)
    (h : ∀ s, s.Sublist t → ‖F (u ++ s) []‖ ≤ η * (s.map A).prod) :
    ‖F u t‖ ≤ η * (t.map fun p => A p + ‖e p‖).prod := by
  induction t generalizing u η with
  | nil => simpa using h [] (List.Sublist.refl _)
  | cons p t ih =>
    have keep := ih (u ++ [p]) (η * A p) (fun s hs => by
      simpa [mul_assoc] using h (p :: s) (hs.cons₂ p))
    have drop := ih u η (fun s hs => h s (hs.cons p))
    rw [hF]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, List.map_cons, List.prod_cons]
    exact (add_le_add keep (mul_le_mul_of_nonneg_left drop (norm_nonneg _))).trans_eq (by ring)

theorem weights_nonneg (A : α → ℝ) (w : List α) (h : ∀ p ∈ w, 0 ≤ A p) :
    0 ≤ (w.map A).prod := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_nonneg (h _ (by simp)) (ih fun q hq => h _ (by simp [hq]))

theorem weights_mono (A B : α → ℝ) (w : List α) (h : ∀ p ∈ w, 0 ≤ A p)
    (hb : ∀ p ∈ w, A p ≤ B p) : (w.map A).prod ≤ (w.map B).prod := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have ha : ∀ q ∈ w, 0 ≤ A q := fun q hq => h _ (by simp [hq])
    have hp := hb p (by simp)
    simp only [List.map_cons,List.prod_cons]
    exact mul_le_mul hp (ih ha (fun q hq => hb _ (by simp [hq])))
      (weights_nonneg A w ha) ((h _ (by simp)).trans hp)

theorem product_cost (A t : α → ℝ) (w : List α) (ha : ∀ p ∈ w, 0 ≤ A p)
    (he : ∀ p ∈ w, ‖e p‖ ≤ t p * A p) :
    (w.map fun p => A p + ‖e p‖).prod ≤ Real.exp (w.map t).sum * (w.map A).prod := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have ha' : ∀ q ∈ w, 0 ≤ A q := fun q h => ha q (List.mem_cons_of_mem _ h)
    have h₁ := ha p (by simp)
    have h₂ := he p (by simp)
    have b : A p + ‖e p‖ ≤ Real.exp (t p) * A p := by
      calc
        _ ≤ (t p + 1) * A p := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) h₁
    have c := ih ha' (fun q h => he q (List.mem_cons_of_mem _ h))
    have b0 : 0 ≤ (w.map fun q => A q + ‖e q‖).prod := by
      exact weights_nonneg _ w fun q hq => add_nonneg (ha' q hq) (norm_nonneg _)
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    exact (mul_le_mul b c b0 (mul_nonneg (Real.exp_pos _).le h₁)).trans_eq (by ring)

theorem Translation.payment (hF : Translation F e) (w : List α) (A t : α → ℝ)
    {B η : ℝ} (hη : 0 ≤ η)
    (h : ∀ s, s.Sublist w → ‖F s []‖ ≤ η * (s.map A).prod)
    (ha : ∀ p ∈ w, 0 ≤ A p) (he : ∀ p ∈ w, ‖e p‖ ≤ t p * A p)
    (hb : (w.map t).sum ≤ B) :
    ‖F [] w‖ ≤ η * Real.exp B * (w.map A).prod := by
  have ha0 := weights_nonneg A w ha
  rw [mul_assoc]
  exact (hF.weighted w [] A η h).trans (mul_le_mul_of_nonneg_left
    ((product_cost A t w ha he).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hb) ha0)) hη)

#print axioms MassLift.Translation.weighted
#print axioms MassLift.weights_nonneg
#print axioms MassLift.weights_mono
#print axioms MassLift.product_cost
#print axioms MassLift.Translation.payment

end MassLift
end
