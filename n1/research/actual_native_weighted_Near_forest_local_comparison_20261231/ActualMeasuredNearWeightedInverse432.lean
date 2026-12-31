import Mathlib.Algebra.Module.Basic

namespace ActualMeasuredNear432

variable {I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The available-position transform. A position marked true may
    stay true or be consumed into false by its own close factor. -/
def closeMix (k : I → R) :
    List (Bool × I) → (List (Bool × I) → V) → V
  | [], F => F []
  | (false,i) :: xs, F =>
      closeMix k xs (fun m => F ((false,i) :: m))
  | (true,i) :: xs, F =>
      closeMix k xs (fun m =>
        F ((true,i) :: m) + k i • F ((false,i) :: m))

theorem closeMix_add (k : I → R) (xs : List (Bool × I))
    (F H : List (Bool × I) → V) :
    closeMix k xs (fun m => F m + H m) =
      closeMix k xs F + closeMix k xs H := by
  induction xs generalizing F H with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b
    · simp only [closeMix]
      exact ih _ _
    · simp only [closeMix]
      have h :
          (fun m => (F ((true,i)::m) + H ((true,i)::m)) +
                    k i • (F ((false,i)::m) + H ((false,i)::m))) =
          (fun m => (F ((true,i)::m) + k i • F ((false,i)::m)) +
                    (H ((true,i)::m) + k i • H ((false,i)::m))) := by
        funext m
        rw [smul_add, add_add_add_comm]
      rw [h]
      exact ih _ _

theorem closeMix_smul (k : I → R) (xs : List (Bool × I))
    (c : R) (F : List (Bool × I) → V) :
    closeMix k xs (fun m => c • F m) = c • closeMix k xs F := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b
    · simp only [closeMix]
      exact ih _
    · simp only [closeMix]
      have h :
          (fun m => c • F ((true,i)::m) + k i • (c • F ((false,i)::m))) =
          (fun m => c • (F ((true,i)::m) + k i • F ((false,i)::m))) := by
        funext m
        rw [smul_add, smul_comm (k i) c]
      rw [h]
      exact ih _

/-- The original signed sublist composition. Each occurrence is
    retained exactly once even if field types repeat. -/
theorem closeMix_comp (k l : I → R) (xs : List (Bool × I))
    (F : List (Bool × I) → V) :
    closeMix k xs (fun m => closeMix l m F) =
      closeMix (fun i => k i + l i) xs F := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b
    · simp only [closeMix]
      exact ih _
    · simp only [closeMix]
      have h :
          (fun m => closeMix l m (fun n =>
                F ((true,i)::n) + l i • F ((false,i)::n))
                + k i • closeMix l m (fun n => F ((false,i)::n))) =
          (fun m => closeMix l m (fun n =>
                F ((true,i)::n) + (k i + l i) • F ((false,i)::n))) := by
         funext m
         rw [← closeMix_smul, ← closeMix_add]
         apply congrArg (closeMix l m)
         funext n
         rw [add_assoc, ← add_smul, add_comm (l i) (k i)]
      rw [h]
      exact ih _

theorem closeMix_zero (xs : List (Bool × I))
    (F : List (Bool × I) → V) :
    closeMix (fun _ => (0 : R)) xs F = F xs := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b
    · simp only [closeMix]
      exact ih _
    · simp only [closeMix, zero_smul, add_zero]
      exact ih _

/-- Near(4): negative close factors on every newly set-aside position. -/
def completed (eta : I → R) :
    List (Bool × I) → (List (Bool × I) → V) → V :=
  closeMix (fun i => - eta i)

/-- Near(5): the exact recovery on the distinguished-insertion array. -/
def restored (eta : I → R) :
    List (Bool × I) → (List (Bool × I) → V) → V :=
  closeMix eta

theorem restored_completed (eta : I → R) (xs : List (Bool × I))
    (F : List (Bool × I) → V) :
    restored eta xs (fun m => completed eta m F) = F xs := by
  unfold restored completed
  rw [closeMix_comp]
  have h : (fun i => eta i + -eta i) = (fun _ => (0 : R)) := by
    funext i
    exact add_neg_cancel _
  rw [h, closeMix_zero]

theorem completed_restored (eta : I → R) (xs : List (Bool × I))
    (F : List (Bool × I) → V) :
    completed eta xs (fun m => restored eta m F) = F xs := by
  unfold restored completed
  rw [closeMix_comp]
  have h : (fun i => -eta i + eta i) = (fun _ => (0 : R)) := by
    funext i
    exact neg_add_cancel _
  rw [h, closeMix_zero]

#print axioms closeMix_add
#print axioms closeMix_smul
#print axioms closeMix_comp
#print axioms closeMix_zero
#print axioms restored_completed
#print axioms completed_restored

end ActualMeasuredNear432
