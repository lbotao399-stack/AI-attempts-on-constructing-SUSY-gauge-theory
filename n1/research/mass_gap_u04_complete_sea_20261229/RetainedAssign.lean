import XuGap.DiagonalPairs

/-!
# An optional output position separates into three occupation patterns
-/

noncomputable section
open XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {J : Type} (l : List J) (F G : List J → List J → ℝ)

theorem sum_add :
    assign l (fun a b => F a b + G a b) = assign l F + assign l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons x xs ih =>
    rw [assign_cons,assign_cons,assign_cons,
      ih (fun a b => F (x::a) b) (fun a b => G (x::a) b),
      ih (fun a b => F a (x::b)) (fun a b => G a (x::b))]
    abel

theorem sum_smul (t : ℝ) :
    assign l (fun a b => t * F a b) = t * assign l F := by
  induction l generalizing F with
  | nil => rfl
  | cons x xs ih =>
    rw [assign_cons,assign_cons,mul_add,ih (fun a b => F (x::a) b),
      ih (fun a b => F a (x::b))]

theorem sum_mono (h : ∀ a b, F a b ≤ G a b) : assign l F ≤ assign l G := by
  induction l generalizing F G with
  | nil => exact h _ _
  | cons x xs ih =>
    rw [assign_cons,assign_cons]
    exact add_le_add (ih _ _ fun _ _ => h _ _) (ih _ _ fun _ _ => h _ _)

theorem sum_nonnegative (h : ∀ a b, 0 ≤ F a b) : 0 ≤ assign l F := by
  rw [← assign_zero l]
  exact sum_mono _ _ _ h

variable {P : List J → ℝ} (a : List J) (x : J)

theorem split_optional (h : PairRules P) :
    convPairs (fun b => P b + P (x::b)) l a a =
      convPairs P l a a + convPairs P (l++[x]) a a +
      convPairs P l (x::a) (x::a) := by
  simp only [convPairs,assign_append,assign_cons,assign_nil,List.append_nil,
    List.append_assoc,List.singleton_append,List.nil_append,h.push]
  rw [← sum_add,← sum_add]
  apply congrArg (assign l)
  funext r s
  ring

#print axioms XuGap.OriginalMeasure.Occupied.Mass.sum_add
#print axioms XuGap.OriginalMeasure.Occupied.Mass.sum_smul
#print axioms XuGap.OriginalMeasure.Occupied.Mass.sum_mono
#print axioms XuGap.OriginalMeasure.Occupied.Mass.sum_nonnegative
#print axioms XuGap.OriginalMeasure.Occupied.Mass.split_optional

end XuGap.OriginalMeasure.Occupied.Mass
