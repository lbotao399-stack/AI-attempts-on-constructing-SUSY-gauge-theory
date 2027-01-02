import ExactContacts.Derivation

/-!
# Signed Wick subtraction, on all words

The map for a pairing `B` subtracts a contraction. Its inverse adds one.
The proof uses only that the two slots in a contraction are odd. It
works before passing to the exterior algebra and before integration.
-/

noncomputable section
namespace ExactContacts

variable {X : Type} {odd : X → Bool} {B D : X → X → ℂ}

structure Supported (odd : X → Bool) (B : X → X → ℂ) : Prop where
  row : ∀ x, Fermionic odd (B x)
  even : ∀ x, odd x = false → B x = 0

theorem Supported.neg (h : Supported odd B) : Supported odd (-B) := by
  constructor
  · intro x y e; simp [h.row x y e]
  · intro x e; simp [h.even x e]

theorem Supported.add (h : Supported odd B) (k : Supported odd D) :
    Supported odd (B + D) := by
  constructor
  · intro x y e; simp [h.row x y e, k.row x y e]
  · intro x e; simp [h.even x e, k.even x e]

def wickList (odd : X → Bool) (B : X → X → ℂ) : List X → FreeAlgebra ℂ X
  | [] => 1
  | x :: l => FreeAlgebra.ι ℂ x * wickList odd B l - cut odd (B x) (wickList odd B l)

def wick (odd : X → Bool) (B : X → X → ℂ) : Module.End ℂ (FreeAlgebra ℂ X) :=
  extend (wickList odd B)

theorem wick_letters (odd : X → Bool) (B : X → X → ℂ) (l : List X) :
    wick odd B (letters l) = wickList odd B l := extend_letters _ _

theorem wick_one (odd : X → Bool) (B : X → X → ℂ) : wick odd B 1 = 1 := by
  rw [← letters_nil, wick_letters, wickList, letters_nil]

theorem wick_cons (odd : X → Bool) (B : X → X → ℂ) (x : X) (P : FreeAlgebra ℂ X) :
    wick odd B (FreeAlgebra.ι ℂ x * P) =
      FreeAlgebra.ι ℂ x * wick odd B P - cut odd (B x) (wick odd B P) := by
  induction P using by_words with
  | word l => rw [← letters_cons, wick_letters, wickList, wick_letters]
  | add P Q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, mul_add, map_add]
    abel
  | smul c P hp =>
    rw [mul_smul_comm, map_smul, hp, map_smul, mul_smul_comm, smul_sub, map_smul]

theorem cut_wick (h : Supported odd B) {r : X → ℂ} (hr : Fermionic odd r)
    (P : FreeAlgebra ℂ X) : cut odd r (wick odd B P) = wick odd B (cut odd r P) := by
  induction P using by_letters with
  | one => rw [wick_one, cut_one, map_zero]
  | cons x P ih =>
    rw [wick_cons, map_sub, cut_cons, cut_cons, map_add, map_smul, map_smul, wick_cons, ih]
    cases e : odd x with
    | false => simp [h.even x e, cut_zero]
    | true =>
      rw [cut_anti odd hr (h.row x), ih]
      simp [pass, e]
      abel
  | add P Q hp hq => simp only [map_add, hp, hq]
  | smul c P hp => simp only [map_smul, hp]

theorem wick_zero (odd : X → Bool) (P : FreeAlgebra ℂ X) : wick odd 0 P = P := by
  induction P using by_letters with
  | one => rw [wick_one]
  | cons x P ih => rw [wick_cons, Pi.zero_apply, cut_zero, sub_zero, ih]
  | add P Q hp hq => rw [map_add, hp, hq]
  | smul c P hp => rw [map_smul, hp]

theorem wick_add (h : Supported odd B) (k : Supported odd D) (P : FreeAlgebra ℂ X) :
    wick odd B (wick odd D P) = wick odd (B + D) P := by
  induction P using by_letters with
  | one => rw [wick_one, wick_one, wick_one]
  | cons x P ih =>
    rw [wick_cons, map_sub, wick_cons, ← cut_wick h (k.row x), ih,
      wick_cons, Pi.add_apply, cut_add, sub_sub]
  | add P Q hp hq => simp only [map_add, hp, hq]
  | smul c P hp => simp only [map_smul, hp]

theorem wick_inv (h : Supported odd B) (P : FreeAlgebra ℂ X) :
    wick odd (-B) (wick odd B P) = P := by
  rw [wick_add h.neg h, neg_add_cancel, wick_zero]

theorem wick_inv' (h : Supported odd B) (P : FreeAlgebra ℂ X) :
    wick odd B (wick odd (-B) P) = P := by
  rw [wick_add h h.neg, add_neg_cancel, wick_zero]

theorem cut_agree {r s : X → ℂ} (odd : X → Bool) {l : List X}
    (e : ∀ x ∈ l, r x = s x) : cut odd r (letters l) = cut odd s (letters l) := by
  induction l with
  | nil => rw [letters_nil, cut_one, cut_one]
  | cons x l ih =>
    rw [letters_cons, cut_cons, cut_cons, e x List.mem_cons_self,
      ih fun y hy => e y (List.mem_cons_of_mem x hy)]

/-- Only pairs of different positions in the original order enter. -/
theorem wick_agree (h : Supported odd B) (k : Supported odd D) {l : List X}
    (e : l.Pairwise fun x y => B x y = D x y) :
    wick odd B (letters l) = wick odd D (letters l) := by
  induction l with
  | nil => rw [letters_nil, wick_one, wick_one]
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.pairwise_cons.mp e
    rw [letters_cons, wick_cons, wick_cons, ih b, cut_wick k (h.row x),
      cut_wick k (k.row x), cut_agree odd a]

end ExactContacts
