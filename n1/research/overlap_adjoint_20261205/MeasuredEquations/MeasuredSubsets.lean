import MeasuredBlocks

/-! Partial completions indexed by positions, allowing repeated labels. -/
namespace XuGap.MeasuredWard

variable {I E G : Type*} [AddCommGroup E] [AddCommGroup G]

def picked : List (Bool × I) → List I
  | [] => []
  | (b, i) :: xs => if b then i :: picked xs else picked xs

def unpicked : List (Bool × I) → List I
  | [] => []
  | (b, i) :: xs => if b then unpicked xs else i :: unpicked xs

def inversions (r : I → Bool) : List (Bool × I) → Bool
  | [] => false
  | (b, i) :: xs =>
      if b then inversions r xs
      else (r i && grade r (picked xs)) ^^ inversions r xs

theorem cross_word (r : I → Bool) (R : I → E → E)
    (hf : ∀ i b x, R i (flipSign b x) = flipSign b (R i x))
    (hc : ∀ i j x, R i (R j x) = flipSign (r i && r j) (R j (R i x)))
    (i : I) (is : List I) (x : E) :
    R i (word R is x) = flipSign (r i && grade r is) (word R is (R i x)) := by
  induction is with
  | nil => simp [word, grade, flipSign]
  | cons j is ih =>
    simp only [word, grade]
    rw [hc, ih, hf, flip_flip]
    congr 1
    generalize grade r is = t
    cases r i <;> cases r j <;> cases t <;> rfl

theorem sort_rows (r : I → Bool) (R : I → E → E)
    (hf : ∀ i b x, R i (flipSign b x) = flipSign b (R i x))
    (hc : ∀ i j x, R i (R j x) = flipSign (r i && r j) (R j (R i x)))
    (xs : List (Bool × I)) (x : E) :
    flipSign (inversions r xs) (word R (picked xs) (word R (unpicked xs) x)) =
      word R (xs.map Prod.snd) x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b
    · simp only [picked, unpicked, inversions, Bool.false_eq_true, if_false, List.map, word]
      rw [← ih, hf, cross_word r R hf hc i (picked xs), flip_flip, Bool.xor_comm]
    · simp only [picked, unpicked, inversions, if_true, List.map, word]
      rw [← ih, hf]

/-- Sum over the submasks of the input. Every index is retained exactly once. -/
def cube : List (Bool × I) → (List (Bool × I) → G) → G
  | [], F => F []
  | (b,i) :: xs, F =>
      cube xs (fun m => F ((false,i) :: m)) +
        if b then cube xs (fun m => F ((true,i) :: m)) else 0

theorem cube_add (xs : List (Bool × I)) (F H : List (Bool × I) → G) :
    cube xs (fun m => F m + H m) = cube xs F + cube xs H := by
  induction xs generalizing F H with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b <;> simp only [cube, Bool.false_eq_true, if_false, if_true, add_zero]
    · exact ih _ _
    · rw [ih (fun m => F ((false,i) :: m)) (fun m => H ((false,i) :: m)),
          ih (fun m => F ((true,i) :: m)) (fun m => H ((true,i) :: m)),
          add_add_add_comm]

theorem cube_neg (xs : List (Bool × I)) (F : List (Bool × I) → G) :
    cube xs (fun m => - F m) = - cube xs F := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b <;> simp only [cube, Bool.false_eq_true, if_false, if_true, add_zero]
    · exact ih _
    · rw [ih (fun m => F ((false,i) :: m)), ih (fun m => F ((true,i) :: m)),
          neg_add_rev, add_comm]

def alternating (F : List I → G) (m : List (Bool × I)) : G :=
  flipSign (grade (fun _ => true) (picked m)) (F (m.map Prod.snd))

theorem alternate_step (F : List I → G) (i : I) (xs : List (Bool × I)) :
    alternating F ((true,i) :: xs) = - alternating F ((false,i) :: xs) := by
  simp only [alternating, picked, grade, Bool.false_eq_true, if_false, if_true, List.map]
  cases grade (fun _ => true) (picked xs) <;> simp [flipSign]

theorem cube_cancel (xs : List (Bool × I)) (F : List I → G) (h : picked xs ≠ []) :
    cube xs (alternating F) = 0 := by
  induction xs generalizing F with
  | nil => exact (h rfl).elim
  | cons a xs ih =>
    obtain ⟨b,i⟩ := a
    cases b
    · simp only [cube, Bool.false_eq_true, if_false, add_zero]
      exact ih (fun is => F (i :: is)) h
    · simp only [cube, if_true, alternate_step]
      rw [cube_neg, add_neg_cancel]

/-- The sign and argument of the piece C_J in (9). -/
def piece (ω : E →+ G) (M : E →+ E) (ℓ p : I → Bool)
    (L : I → E →+ E) (P R : I → E → E) (x : E) (m : List (Bool × I)) : G :=
  flipSign (pieceParity ℓ p (picked m) (inversions (rowGrade ℓ p) m))
    (ω (hits ℓ L M (picked m) (word P (picked m) (word R (unpicked m) x))))

def rest (ω : E →+ G) (M : E →+ E) (ℓ p : I → Bool)
    (L : I → E →+ E) (P R : I → E → E) (x : E) (m : List (Bool × I)) : G :=
  measuredError ω M ℓ p L P R (picked m) (inversions (rowGrade ℓ p) m)
    (word R (unpicked m) x)

theorem piece_split (ω : E →+ G) (M : E →+ E) (ℓ p : I → Bool)
    (L : I → E →+ E) (P R : I → E → E) (h : ∀ i x, ω (L i x) = 0)
    (hf : ∀ i b x, R i (flipSign b x) = flipSign b (R i x))
    (hc : ∀ i j x, R i (R j x) =
        flipSign (rowGrade ℓ p i && rowGrade ℓ p j) (R j (R i x)))
    (x : E) (m : List (Bool × I)) :
    piece ω M ℓ p L P R x m =
      rest ω M ℓ p L P R x m + alternating (fun is => ω (M (word R is x))) m := by
  rw [piece, front_block ω M ℓ p L P R h,
    ← map_flip ω (inversions (rowGrade ℓ p) m), ← map_flip M,
    sort_rows (rowGrade ℓ p) R hf hc]
  rfl

/-- Exact cancellation for any nonempty choice of equations to complete.
All unselected rows retain their physical values in each summand. -/
theorem partial_completion (ω : E →+ G) (M : E →+ E) (ℓ p : I → Bool)
    (L : I → E →+ E) (P R : I → E → E) (h : ∀ i x, ω (L i x) = 0)
    (hf : ∀ i b x, R i (flipSign b x) = flipSign b (R i x))
    (hc : ∀ i j x, R i (R j x) =
        flipSign (rowGrade ℓ p i && rowGrade ℓ p j) (R j (R i x)))
    (x : E) (xs : List (Bool × I)) (hne : picked xs ≠ []) :
    cube xs (piece ω M ℓ p L P R x) = cube xs (rest ω M ℓ p L P R x) := by
  have he := funext (piece_split ω M ℓ p L P R h hf hc x)
  rw [he, cube_add, cube_cancel _ _ hne, add_zero]

#print axioms cross_word
#print axioms sort_rows
#print axioms cube_add
#print axioms cube_neg
#print axioms alternate_step
#print axioms cube_cancel
#print axioms piece_split
#print axioms partial_completion

end XuGap.MeasuredWard
