import Mathlib

/-!
# A signed contraction acting on the free algebra

There are no exchange relations here.  Each occurrence is differentiated
in its original position, including repeated occurrences.  The sign is
picked up only on passing odd letters.  The matrix entries and the two
rows of a pairing are complex-linear.
-/

noncomputable section

namespace ExactContacts

variable {X : Type} {Y : Type} [AddCommMonoid Y] [Module ℂ Y]

/-- Extend a function on occurrence lists linearly, as in the lattice order map. -/
def extend (f : List X → Y) : FreeAlgebra ℂ X →ₗ[ℂ] Y :=
  Finsupp.linearCombination ℂ (fun l : FreeMonoid X => f l.toList) ∘ₗ
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := X)).toLinearMap

def letters (l : List X) : FreeAlgebra ℂ X := (l.map (FreeAlgebra.ι ℂ)).prod

theorem letters_nil : letters ([] : List X) = 1 := rfl

theorem letters_cons (x : X) (l : List X) :
    letters (x :: l) = FreeAlgebra.ι ℂ x * letters l := by simp [letters]

theorem extend_letters (f : List X → Y) (l : List X) : extend f (letters l) = f l := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (letters l) =
      Finsupp.single (FreeMonoid.ofList l) (1 : ℂ) := by
    induction l with
    | nil => rw [letters_nil, map_one]; rfl
    | cons x l ih =>
      rw [letters_cons, map_mul, ih]
      have e : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := X))
          (FreeAlgebra.ι ℂ x) = MonoidAlgebra.single (FreeMonoid.of x) (1 : ℂ) := by
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
      rw [e]
      erw [MonoidAlgebra.single_mul_single]
      rw [one_mul]; rfl
  rw [extend, LinearMap.comp_apply]
  erw [h, Finsupp.linearCombination_single]
  rw [one_smul]; rfl

/-- Induction using only left multiplication by one letter, scalars and sums. -/
theorem by_letters {C : FreeAlgebra ℂ X → Prop}
    (one : C 1)
    (cons : ∀ (x : X) P, C P → C (FreeAlgebra.ι ℂ x * P))
    (add : ∀ P Q, C P → C Q → C (P + Q))
    (smul : ∀ (c : ℂ) P, C P → C (c • P))
    (P : FreeAlgebra ℂ X) : C P := by
  have h : ∀ Q, C Q → C (P * Q) := by
    induction P using FreeAlgebra.induction with
    | grade0 c => intro Q hQ; rw [← Algebra.smul_def]; exact smul c Q hQ
    | grade1 x => exact cons x
    | mul P T hp ht => intro Q hQ; rw [mul_assoc]; exact hp _ (ht Q hQ)
    | add P T hp ht => intro Q hQ; rw [add_mul]; exact add _ _ (hp Q hQ) (ht Q hQ)
  simpa only [mul_one] using h 1 one

theorem by_words {C : FreeAlgebra ℂ X → Prop}
    (word : ∀ l, C (letters l))
    (add : ∀ P Q, C P → C Q → C (P + Q))
    (smul : ∀ (c : ℂ) P, C P → C (c • P))
    (P : FreeAlgebra ℂ X) : C P := by
  have h : ∀ l, C (letters l * P) := by
    induction P using by_letters with
    | one => intro l; rw [mul_one]; exact word l
    | cons x P ih =>
      intro l
      have e : letters (l ++ [x]) = letters l * FreeAlgebra.ι ℂ x := by simp [letters]
      rw [← mul_assoc, ← e]
      exact ih _
    | add P Q hp hq => intro l; rw [mul_add]; exact add _ _ (hp l) (hq l)
    | smul c P hp => intro l; rw [mul_smul_comm]; exact smul _ _ (hp l)
  simpa only [letters_nil, one_mul] using h []

variable (odd : X → Bool)

def pass (x : X) : ℂ := if odd x then -1 else 1

theorem pass_sq (x : X) : pass odd x * pass odd x = 1 := by
  unfold pass
  split <;> norm_num

/-- A contraction row vanishes on even letters. -/
def Fermionic (r : X → ℂ) : Prop := ∀ x, odd x = false → r x = 0

def cutList (r : X → ℂ) : List X → FreeAlgebra ℂ X
  | [] => 0
  | x :: l => r x • letters l + pass odd x • (FreeAlgebra.ι ℂ x * cutList r l)

def cut (r : X → ℂ) : Module.End ℂ (FreeAlgebra ℂ X) := extend (cutList odd r)

theorem cut_letters (r : X → ℂ) (l : List X) :
    cut odd r (letters l) = cutList odd r l := extend_letters _ _

theorem cut_one (r : X → ℂ) : cut odd r 1 = 0 := by
  rw [← letters_nil, cut_letters, cutList]

theorem cut_cons (r : X → ℂ) (x : X) (P : FreeAlgebra ℂ X) :
    cut odd r (FreeAlgebra.ι ℂ x * P) =
      r x • P + pass odd x • (FreeAlgebra.ι ℂ x * cut odd r P) := by
  induction P using by_words with
  | word l => rw [← letters_cons, cut_letters, cutList, cut_letters]
  | add P Q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, mul_add, smul_add, smul_add]
    abel
  | smul c P hp =>
    rw [mul_smul_comm, map_smul, hp, map_smul, mul_smul_comm, smul_add,
      smul_comm c (r x), smul_comm c (pass odd x)]

theorem cut_add (r s : X → ℂ) (P : FreeAlgebra ℂ X) :
    cut odd (r + s) P = cut odd r P + cut odd s P := by
  induction P using by_letters with
  | one => simp only [cut_one, add_zero]
  | cons x P ih =>
    simp only [cut_cons, Pi.add_apply, ih, add_smul, mul_add, smul_add]
    abel
  | add P Q hp hq => rw [map_add, hp, hq, map_add, map_add]; abel
  | smul c P hp => rw [map_smul, hp, map_smul, map_smul, smul_add]

theorem cut_zero (P : FreeAlgebra ℂ X) : cut odd 0 P = 0 := by
  have h := cut_add odd 0 0 P
  rw [zero_add] at h
  exact (add_left_cancel (show cut odd 0 P + 0 = _ from (add_zero _).trans h)).symm

theorem cut_smul (c : ℂ) (r : X → ℂ) (P : FreeAlgebra ℂ X) :
    cut odd (c • r) P = c • cut odd r P := by
  induction P using by_letters with
  | one => simp only [cut_one, smul_zero]
  | cons x P ih =>
    rw [cut_cons, cut_cons, ih, Pi.smul_apply, smul_eq_mul, mul_smul, mul_smul_comm,
        smul_add, smul_comm c (pass odd x)]
  | add P Q hp hq => rw [map_add, hp, hq, map_add, smul_add]
  | smul d P hp => rw [map_smul, hp, map_smul, smul_comm d c]

theorem cut_sum {ι : Type} (s : Finset ι) (r : ι → X → ℂ) (P : FreeAlgebra ℂ X) :
    cut odd (∑ i ∈ s, r i) P = ∑ i ∈ s, cut odd (r i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, cut_zero, Finset.sum_empty]
  | @insert i s hi ih => rw [Finset.sum_insert hi, cut_add, ih, Finset.sum_insert hi]

/-- Odd derivatives anticommute on the free algebra itself. -/
theorem cut_anti {r s : X → ℂ} (hr : Fermionic odd r) (hs : Fermionic odd s)
    (P : FreeAlgebra ℂ X) : cut odd r (cut odd s P) = -cut odd s (cut odd r P) := by
  induction P using by_letters with
  | one => simp only [cut_one, map_zero, neg_zero]
  | cons x P ih =>
    simp only [cut_cons, map_add, map_smul, ih, mul_neg]
    cases e : odd x with
    | false => simp [pass, e, hr x e, hs x e]
    | true => simp [pass, e]; abel
  | add P Q hp hq => simp only [map_add, hp, hq, neg_add]
  | smul c P hp => simp only [map_smul, hp, smul_neg]

end ExactContacts
