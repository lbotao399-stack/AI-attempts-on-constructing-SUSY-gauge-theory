import XuGap.RetainedRoots
import XuGap.RetainedAssign

/-!
# Keep the split of the prescribed single positions through every positive mixture
-/

noncomputable section
open XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

theorem root_plus {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x+y) ≤ √x + √y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  rw [add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

variable {J : Type} (j : List J) (F G : List J → ℝ)

theorem root_assign (f : List J → List J → ℝ) (h : ∀ a b, 0 ≤ f a b) :
    √(assign j f) ≤ assign j (fun a b => √(f a b)) := by
  induction j generalizing f with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [assign_cons,assign_cons]
    exact (root_plus (sum_nonnegative _ _ fun _ _ => h _ _)
      (sum_nonnegative _ _ fun _ _ => h _ _)).trans
      (add_le_add (ih _ fun _ _ => h _ _) (ih _ fun _ _ => h _ _))

def splitSum := assign j (fun a b => √(F a * F b))

theorem split_nonneg : 0 ≤ splitSum j F :=
  sum_nonnegative _ _ fun _ _ => Real.sqrt_nonneg _

theorem split_bound (h : ∀ a, 0 ≤ F a) :
    √(assign j (fun a b => F a * F b)) ≤ splitSum j F :=
  root_assign j _ (fun a b => mul_nonneg (h a) (h b))

theorem split_mix {t : ℝ} (ht : 0 ≤ t) (h : ∀ a, 0 ≤ F a) (g : ∀ a, 0 ≤ G a) :
    splitSum j F + t * splitSum j G ≤ splitSum j (fun a => F a + t * G a) := by
  unfold splitSum
  rw [← sum_smul,← sum_add]
  exact sum_mono _ _ _ fun a b => root_mix (h a) (g a) (h b) (g b) ht

#print axioms XuGap.OriginalMeasure.Occupied.Mass.root_plus
#print axioms XuGap.OriginalMeasure.Occupied.Mass.root_assign
#print axioms XuGap.OriginalMeasure.Occupied.Mass.splitSum
#print axioms XuGap.OriginalMeasure.Occupied.Mass.split_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.Mass.split_bound
#print axioms XuGap.OriginalMeasure.Occupied.Mass.split_mix

end XuGap.OriginalMeasure.Occupied.Mass
