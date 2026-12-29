import MeasuredSubsets

/-! The change to completed sublists loses no contact data. -/

namespace XuGap.MeasuredWard

variable {I G : Type*} [AddCommGroup G]

def recover : List (Bool × I) → (List (Bool × I) → G) → G
  | [], F => F []
  | (false,i) :: xs, F => recover xs (fun m => F ((false,i) :: m))
  | (true,i) :: xs, F =>
      recover xs (fun m => F ((true,i) :: m) - F ((false,i) :: m))

theorem recover_cube (xs : List (Bool × I)) (F : List (Bool × I) → G) :
    recover xs (fun m => cube m F) = F xs := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b
    · simp only [recover, cube, Bool.false_eq_true, if_false, add_zero]
      exact ih (fun m => F ((false,i) :: m))
    · simp only [recover, cube, Bool.false_eq_true, if_false, if_true, add_zero,
        add_sub_cancel_left]
      exact ih (fun m => F ((true,i) :: m))

theorem cube_sub (xs : List (Bool × I)) (F H : List (Bool × I) → G) :
    cube xs (fun m => F m - H m) = cube xs F - cube xs H := by
  simp only [sub_eq_add_neg]
  rw [cube_add, cube_neg]

theorem cube_recover (xs : List (Bool × I)) (F : List (Bool × I) → G) :
    cube xs (fun m => recover m F) = F xs := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b
    · simp only [cube, recover, Bool.false_eq_true, if_false, add_zero]
      exact ih (fun m => F ((false,i) :: m))
    · simp only [cube, recover, if_true]
      rw [ih (fun m => F ((false,i) :: m)),
          ih (fun m => F ((true,i) :: m) - F ((false,i) :: m)), add_sub_cancel]

theorem cube_injective (F H : List (Bool × I) → G)
    (h : ∀ xs, cube xs F = cube xs H) : F = H := by
  funext xs
  have hh := congrArg (recover xs) (funext h)
  simpa only [recover_cube] using hh

/-- A direct expression of the finite prescription's independence of how
unselected slots are subsequently specified. -/
theorem cube_congr (xs : List (Bool × I)) (F H : List (Bool × I) → G)
    (h : ∀ m, m.map Prod.snd = xs.map Prod.snd → F m = H m) :
    cube xs F = cube xs H := by
  induction xs generalizing F H with
  | nil => exact h [] rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    have hh (t : Bool) :
        cube xs (fun m => F ((t,i) :: m)) = cube xs (fun m => H ((t,i) :: m)) := by
      apply ih
      intro m hm
      exact h _ (by simp only [List.map, hm])
    cases b <;> simp only [cube, hh, Bool.false_eq_true, if_false, if_true]

#print axioms recover_cube
#print axioms cube_sub
#print axioms cube_recover
#print axioms cube_injective
#print axioms cube_congr

end XuGap.MeasuredWard
