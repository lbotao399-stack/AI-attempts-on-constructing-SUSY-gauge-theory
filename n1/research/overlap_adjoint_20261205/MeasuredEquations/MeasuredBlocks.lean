import MeasuredWard

/-! Exact decomposition of the error into the first departures from the
principal block. Each defect has an explicit prefix and an untouched tail. -/

namespace XuGap.MeasuredWard

variable {I E G : Type*} [AddCommGroup E] [AddCommGroup G]

/-- Grade of the row Rᵢ = Lᵢ(Pᵢ). -/
def rowGrade (ℓ p : I → Bool) (i : I) := ℓ i ^^ p i

/-- Left multiplication in the prescribed order. -/
def word (P : I → E → E) : List I → E → E
  | [], x => x
  | i :: is, x => P i (word P is x)

theorem row_crossings (ℓ p : I → Bool) (is : List I) :
    crossings (rowGrade ℓ p) ℓ is =
      (crossings ℓ ℓ is ^^ crossings p ℓ is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [crossings, ih, crossings, crossings, rowGrade]
    generalize grade ℓ is = t
    generalize crossings ℓ ℓ is = a
    generalize crossings p ℓ is = b
    cases ℓ i <;> cases p i <;> cases t <;> cases a <;> cases b <;> rfl

/-- A first departure can hit the existing prefix or the rest of the word,
including terms of the second deletion that hit both. -/
def departure (ℓ : I → Bool) (L : I → E →+ E) (P R : I → E → E)
    (W : E → E) (g : Bool) (i : I) (x : E) : E :=
  L i (W (P i x)) - flipSign (ℓ i && g) (W (R i x))

/-- One summand for each possible first departure. Later operators still
act on that summand, in order, even when they differentiate its coefficients. -/
def residual (ℓ p : I → Bool) (L : I → E →+ E) (P R : I → E → E) :
    (E → E) → Bool → List I → E → E
  | _, _, [], _ => 0
  | W, g, i :: is, x =>
      push L is (departure ℓ L P R W g i (word P is x)) +
      flipSign (ℓ i && g)
        (residual ℓ p L P R (W ∘ R i) (g ^^ rowGrade ℓ p i) is x)

private theorem prefix_parity (a b c d e : Bool) :
    ((a && b) ^^ (((b ^^ c) && d) ^^ e)) =
      ((b && (a ^^ d)) ^^ ((c && d) ^^ e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem principal (ℓ p : I → Bool) (L : I → E →+ E) (P R : I → E → E)
    (W : E → E) (g : Bool) (is : List I) (x : E) :
    push L is (W (word P is x)) =
      residual ℓ p L P R W g is x +
      flipSign ((g && grade ℓ is) ^^ crossings (rowGrade ℓ p) ℓ is)
        (W (word R is x)) := by
  induction is generalizing W g with
  | nil => simp [push, word, residual, grade, crossings, flipSign]
  | cons i is ih =>
    have h : L i (W (P i (word P is x))) =
        departure ℓ L P R W g i (word P is x) +
        flipSign (ℓ i && g) ((W ∘ R i) (word P is x)) := by
      simp only [departure, Function.comp_apply, sub_add_cancel]
    rw [push, word, h, push_add, push_flip, ih (W ∘ R i) (g ^^ rowGrade ℓ p i), flip_add, flip_flip,
      residual, word, grade, crossings, prefix_parity, add_assoc]
    rfl

/-- The two signs from the principal part combine with the prefactor in (9). -/
def pieceParity (ℓ p : I → Bool) (is : List I) (perm : Bool) : Bool :=
  crossings p ℓ is ^^ perm

def errorParity (ℓ p : I → Bool) (is : List I) (perm : Bool) : Bool :=
  pieceParity ℓ p is perm ^^ (grade (fun _ => true) is ^^ crossings ℓ ℓ is)

theorem sign_cancel (ℓ p : I → Bool) (is : List I) (perm : Bool) :
    (errorParity ℓ p is perm ^^ crossings (rowGrade ℓ p) ℓ is) =
    (grade (fun _ => true) is ^^ perm) := by
  rw [errorParity, pieceParity, row_crossings]
  generalize crossings p ℓ is = a
  generalize crossings ℓ ℓ is = b
  generalize grade (fun _ => true) is = c
  cases a <;> cases b <;> cases c <;> cases perm <;> rfl

/-- The error remains inside the original measurement and reading. -/
def measuredError (ω : E →+ G) (M : E →+ E) (ℓ p : I → Bool)
    (L : I → E →+ E) (P R : I → E → E) (is : List I) (perm : Bool) (x : E) : G :=
  flipSign (errorParity ℓ p is perm)
    (ω (M (residual ℓ p L P R id false is x)))

/-- Signed equation (10) before estimating the cross-block terms. The argument
x includes the unselected rows. No graded commutation of the equations is used. -/
theorem front_block (ω : E →+ G) (M : E →+ E) (ℓ p : I → Bool)
    (L : I → E →+ E) (P R : I → E → E) (h : ∀ i x, ω (L i x) = 0)
    (is : List I) (perm : Bool) (x : E) :
    flipSign (pieceParity ℓ p is perm) (ω (hits ℓ L M is (word P is x))) =
      measuredError ω M ℓ p L P R is perm x +
      flipSign (grade (fun _ => true) is)
        (flipSign perm (ω (M (word R is x)))) := by
  have hh := principal ℓ p L P R id false is x
  simp only [id_eq, Bool.false_and, Bool.false_xor] at hh
  rw [weak_list ω ℓ L h, flip_flip, hh, map_add, map_add, flip_add,
    map_flip, map_flip, flip_flip, flip_flip, measuredError]
  change _ + flipSign (errorParity ℓ p is perm ^^ _) _ = _
  rw [sign_cancel, errorParity]

#print axioms row_crossings
#print axioms principal
#print axioms sign_cancel
#print axioms front_block

end XuGap.MeasuredWard
