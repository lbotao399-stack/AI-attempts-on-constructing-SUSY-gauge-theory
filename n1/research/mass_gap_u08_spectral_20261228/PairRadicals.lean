import XuGap.IntegratedSquare
import XuGap.CoordinateLine

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Splitting positive products before taking the first moment

The two parts of an assignment are kept separate. A later integral
will use the same normalized paired weights on each side.
-/

variable {J : Type}

theorem split_add (l : List J) (F G : List J → List J → ℝ) :
    assign l (fun a b => F a b + G a b) = assign l F + assign l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons x l ih =>
    rw [assign_cons,assign_cons,assign_cons,
      ih (fun a b => F (x::a) b) (fun a b => G (x::a) b),
      ih (fun a b => F a (x::b)) (fun a b => G a (x::b))]
    abel

theorem split_nonneg (l : List J) (F : List J → List J → ℝ)
    (h : ∀ a b, 0 ≤ F a b) : 0 ≤ assign l F := by
  induction l generalizing F with
  | nil => exact h [] []
  | cons x l ih =>
    rw [assign_cons]
    exact add_nonneg (ih _ fun _ _ => h _ _) (ih _ fun _ _ => h _ _)

theorem split_mono (l : List J) {F G : List J → List J → ℝ}
    (h : ∀ a b, F a b ≤ G a b) : assign l F ≤ assign l G := by
  induction l generalizing F G with
  | nil => exact h [] []
  | cons x l ih =>
    rw [assign_cons,assign_cons]
    exact add_le_add (ih fun a b => h (x::a) b) (ih fun a b => h a (x::b))

theorem split_finite_sum {I : Type} [Fintype I] (l : List J)
    (F : I → List J → List J → ℝ) :
    ∑ i, assign l (F i) = assign l (fun a b => ∑ i, F i a b) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    simp only [assign_cons,sum_add_distrib]
    rw [ih (fun i a b => F i (x::a) b),ih (fun i a b => F i a (x::b))]

theorem radical_subadditive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (add_nonneg hx hy),add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

theorem split_radical (l : List J) (F : List J → List J → ℝ)
    (h : ∀ a b, 0 ≤ F a b) :
    Real.sqrt (assign l F) ≤ assign l (fun a b => Real.sqrt (F a b)) := by
  induction l generalizing F with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [assign_cons,assign_cons]
    exact (radical_subadditive (split_nonneg l _ fun _ _ => h _ _)
      (split_nonneg l _ fun _ _ => h _ _)).trans (add_le_add
        (ih (fun a b => F (x::a) b) fun _ _ => h _ _)
        (ih (fun a b => F a (x::b)) fun _ _ => h _ _))

#print axioms XuGap.OriginalMeasure.Occupied.split_add
#print axioms XuGap.OriginalMeasure.Occupied.split_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.split_mono
#print axioms XuGap.OriginalMeasure.Occupied.split_finite_sum
#print axioms XuGap.OriginalMeasure.Occupied.radical_subadditive
#print axioms XuGap.OriginalMeasure.Occupied.split_radical

end XuGap.OriginalMeasure.Occupied
