import Mathlib.Algebra.Group.Hom.Basic

/-! Signed weak transposition of an ordered list of measured equations.
The operations are allowed to be noncommuting. -/

namespace XuGap.MeasuredWard

variable {I E G : Type*} [AddCommGroup E] [AddCommGroup G]

/-- Boolean exponent of a sign. -/
def flipSign (b : Bool) (x : E) : E := if b then -x else x

theorem flip_add (b : Bool) (x y : E) :
    flipSign b (x + y) = flipSign b x + flipSign b y := by
  cases b <;> simp [flipSign, add_comm]

theorem flip_flip (b c : Bool) (x : E) :
    flipSign b (flipSign c x) = flipSign (b ^^ c) x := by
  cases b <;> cases c <;> simp [flipSign]

theorem flip_twice (b : Bool) (x : E) :
    flipSign b (flipSign b x) = x := by
  rw [flip_flip, Bool.xor_self]
  rfl

theorem map_flip (f : E →+ G) (b : Bool) (x : E) :
    f (flipSign b x) = flipSign b (f x) := by
  cases b <;> simp [flipSign]

def grade (p : I → Bool) : List I → Bool
  | [] => false
  | i :: is => p i ^^ grade p is

/-- The inversion exponent for moving each equation past earlier entries. -/
def crossings (r p : I → Bool) : List I → Bool
  | [] => false
  | i :: is => (r i && grade p is) ^^ crossings r p is

/-- One graded commutator. The first grade belongs to the equation. -/
def bracket (L : E →+ E) (left right : Bool) (T : E → E) (x : E) : E :=
  L (T x) - flipSign (left && right) (T (L x))

/-- The outermost bracket corresponds to the first selected label. -/
def hits (p : I → Bool) (L : I → E →+ E) (M : E → E) : List I → E → E
  | [] => M
  | i :: is => bracket (L i) (p i) (grade p is) (hits p L M is)

/-- Push an argument through the equations in list order. -/
def push (L : I → E →+ E) : List I → E → E
  | [], x => x
  | i :: is, x => push L is (L i x)

theorem push_add (L : I → E →+ E) (is : List I) (x y : E) :
    push L is (x + y) = push L is x + push L is y := by
  induction is generalizing x y with
  | nil => rfl
  | cons i is ih => simp only [push, map_add, ih]

theorem push_flip (L : I → E →+ E) (is : List I) (b : Bool) (x : E) :
    push L is (flipSign b x) = flipSign b (push L is x) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => simp only [push, map_flip, ih]

theorem weak_step (ω : E →+ G) (L : E →+ E) (h : ∀ x, ω (L x) = 0)
    (p q : Bool) (T : E → E) (x : E) :
    ω (bracket L p q T x) = flipSign (!(p && q)) (ω (T (L x))) := by
  rw [bracket, map_sub, h, zero_sub, map_flip]
  cases p <;> cases q <;> simp [flipSign]

/-- Equation (8). The order on the right has not been permuted. -/
theorem weak_list (ω : E →+ G) (p : I → Bool) (L : I → E →+ E)
    (h : ∀ i x, ω (L i x) = 0) (M : E → E) (is : List I) (x : E) :
    ω (hits p L M is x) =
      flipSign (grade (fun _ => true) is ^^ crossings p p is)
        (ω (M (push L is x))) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [hits, weak_step ω (L i) (h i), ih, flip_flip, grade, crossings, push]
    congr 1
    generalize (p i && grade p is) = a
    generalize grade (fun _ => true) is = b
    generalize crossings p p is = c
    cases a <;> cases b <;> cases c <;> rfl

/-- Recursion using just the two kinds of individual generator in (7). -/
def reduced (p : I → Bool) (L : I → E →+ E) (δ : I → E → E) : List I → E → E
  | [] => id
  | i :: is => fun x =>
      δ i (reduced p L δ is x) +
      bracket (L i) (p i) (grade p is) (reduced p L δ is) x

theorem generators (p : I → Bool) (L : I → E →+ E) (M : E →+ E)
    (δ : I → E → E) (h : ∀ i x, L i (M x) = M (δ i x + L i x))
    (is : List I) (x : E) :
    hits p L M is x = M (reduced p L δ is x) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    simp only [hits, reduced, bracket, ih, h, map_add, map_sub, map_flip, add_sub_assoc]

theorem measured_list (ω : E →+ G) (p : I → Bool) (L : I → E →+ E)
    (h : ∀ i x, ω (L i x) = 0) (M : E →+ E) (δ : I → E → E)
    (hd : ∀ i x, L i (M x) = M (δ i x + L i x)) (is : List I) (x : E) :
    ω (M (reduced p L δ is x)) =
      flipSign (grade (fun _ => true) is ^^ crossings p p is)
        (ω (M (push L is x))) := by
  rw [← generators p L M δ hd, weak_list ω p L h]

#print axioms flip_add
#print axioms flip_flip
#print axioms flip_twice
#print axioms map_flip
#print axioms push_add
#print axioms push_flip
#print axioms weak_step
#print axioms weak_list
#print axioms generators
#print axioms measured_list

end XuGap.MeasuredWard
