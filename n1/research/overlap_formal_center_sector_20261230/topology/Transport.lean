import Classes

/- The 2 × 2 determinant and conjugate transpose are explicit. Minimal scalar
   hypotheses let this part run on Lean Std without assuming the conclusion
   about the representation, any gauge ensemble, or a gap. -/
set_option autoImplicit false
namespace Torus.Transport
variable {R : Type} [Neg R] [Add R] [Mul R] {n : Nat}

structure Scalars (R : Type) [Neg R] [Add R] [Mul R] where
  zero : R
  one : R
  rt : R
  bar : R → R
  nn : ∀ a : R, - -a = a
  nm : ∀ a b : R, (-a)*b = -(a*b)
  mn : ∀ a b : R, a*(-b) = -(a*b)
  na : ∀ a b : R, -a + -b = -(a+b)
  bn : ∀ a : R, bar (-a) = -bar a

abbrev Two (R : Type) := Fin 2 → Fin 2 → R
abbrev Three (R : Type) := Fin 3 → Fin 3 → R

def neg (p : Bool) (A : Two R) : Two R := fun i j => if p then -A i j else A i j
def prod (A B : Two R) : Two R := fun i j => A i 0 * B 0 j + A i 1 * B 1 j
def det (A : Two R) := A 0 0 * A 1 1 + -(A 0 1 * A 1 0)
variable (s : Scalars R)
def adj (A : Two R) : Two R := fun i j => s.bar (A j i)
def unit : Two R := fun i j => if i = j then s.one else s.zero
structure Special (A : Two R) : Prop where
  left : prod (adj s A) A = unit s
  right : prod A (adj s A) = unit s
  volume : det A = s.one

include s in
theorem compose (p q : Bool) (A : Two R) :
    neg p (neg q A) = neg (p ^^ q) A := by
  funext i j; cases p <;> cases q <;> simp [neg,s.nn]
include s in
theorem mulNeg (p q : Bool) (A B : Two R) :
    prod (neg p A) (neg q B) = neg (p ^^ q) (prod A B) := by
  funext i j; cases p <;> cases q <;> simp [neg,prod,s.nm,s.mn,s.nn,s.na]
theorem reverseNeg (p : Bool) (A : Two R) : adj s (neg p A) = neg p (adj s A) := by
  funext i j; cases p <;> simp [adj,neg,s.bn]
theorem keepsSU {A : Two R} (h : Special s A) (p : Bool) : Special s (neg p A) where
  left := by rw [reverseNeg,mulNeg s,Bool.xor_self,h.left]; rfl
  right := by rw [reverseNeg,mulNeg s,Bool.xor_self,h.right]; rfl
  volume := by
    have e : det (neg p A) = det A := by
      cases p <;> simp [det,neg,s.nm,s.mn,s.nn]
    exact e.trans h.volume

abbrev SU := {A : Two R // Special s A}
def liftSign (p : Bool) (u : SU s) : SU s := ⟨neg p u.val,keepsSU s u.property p⟩
abbrev Conn (n : Nat) := Axis → X n → SU s
def change (a : Edge n) (U : Conn s n) : Conn s n := fun i x => liftSign s (a i x) (U i x)
theorem involutive (a : Edge n) (U : Conn s n) : change s a (change s a U) = U := by
  funext i x; apply Subtype.ext
  change neg _ (neg _ _) = _
  rw [compose s,Bool.xor_self]; rfl

/-- A word of *oriented* edges. For a reversed edge (i,x,true) the
    positively stored link goes from x to x+e_i in the incidence complex. -/
abbrev Bond (n : Nat) := Axis × X n × Bool
def read (U : Conn s n) (e : Bond n) : Two R :=
  let u := (U e.1 e.2.1).val
  if e.2.2 then adj s u else u
def travel (U : Conn s n) : List (Bond n) → Two R
  | [] => unit s
  | e::es => prod (read s U e) (travel U es)
def crossing (a : Edge n) : List (Bond n) → Bool
  | [] => false
  | e::es => a e.1 e.2.1 ^^ crossing a es
theorem readChange (U : Conn s n) (e : Bond n) (a : Edge n) :
    read s (change s a U) e = neg (a e.1 e.2.1) (read s U e) := by
  rcases e with ⟨i,x,b⟩
  cases b
  · rfl
  · exact reverseNeg s _ _
theorem wordChange (U : Conn s n) (a : Edge n) (es : List (Bond n)) :
    travel s (change s a U) es = neg (crossing a es) (travel s U es) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [travel,readChange,ih,mulNeg s]; rfl
def square (i j : Axis) (x : X n) : List (Bond n) :=
  [(i,x,false),(j,go i x,false),(i,go j x,true),(j,x,true)]
theorem squareSign (i j : Axis) (x : X n) (a : Edge n) :
    crossing a (square i j x) = curl a i j x := by
  simp [square,crossing,curl,D,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
def corrected (B : Face n) (U : Conn s n) (i j : Axis) (x : X n) :=
  neg (B i j x) (travel s U (square i j x))
theorem samePlaquettes (B : Face n) (U : Conn s n) (a : Edge n) :
    corrected s (shift B a) (change s a U) = corrected s B U := by
  funext i j x; simp [corrected,wordChange,squareSign,compose s,shift,Bool.xor_assoc]

/-- Compression of the tensor square in the 00, symmetric 01, 11 basis.
    The mixed index has normalization sqrt(2) on a single mixed leg.
    rt is supplied by the coefficient field. -/
def lo (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0
def hi (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1
def symSquare (A : Two R) : Three R := fun i j =>
  let d := A (lo i) (lo j) * A (hi i) (hi j)
  if i = 1 ∧ j = 1 then d + A 0 1 * A 1 0
  else if i = 1 ∨ j = 1 then s.rt * d else d
theorem insensitive (A : Two R) (p : Bool) :
    symSquare s (neg p A) = symSquare s A := by
  funext i j; cases p <;> simp [symSquare,neg,s.nm,s.mn,s.nn]
theorem wordMatter (U : Conn s n) (a : Edge n) (es : List (Bond n)) :
    symSquare s (travel s (change s a U) es) = symSquare s (travel s U es) := by
  rw [wordChange,insensitive]
theorem conjugation (p : Bool) (A X : Two R) :
    prod (prod (neg p A) X) (adj s (neg p A)) = prod (prod A X) (adj s A) := by
  rw [reverseNeg,show prod (neg p A) X = neg p (prod A X) from
    (mulNeg s p false A X).trans (by rw [Bool.xor_false]),mulNeg s,Bool.xor_self]
  rfl

/-- Four AP boundaries, resolved at the outgoing last links. The extra
    singleton index matches SU.Slot in the port. -/
abbrev Slot := Fin 1 × Fin 3
abbrev Idx (n : Nat) := X n × Fin 4 × Slot
abbrev Op (n : Nat) (R : Type) := Idx n → Idx n → R
local instance : DecidableEq (X n) := fun x y =>
  if h : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 then
    isTrue (by
      funext i
      rcases axisCases i with rfl|rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2)
  else isFalse (by intro e; subst y; simp at h)
def T (U : Conn s n) (i : Axis) : Op n R := fun p q =>
  if q.1 = go i p.1 ∧ p.2.1 = q.2.1 then
    let r := symSquare s (U i p.1).val p.2.2.2 q.2.2.2
    if last (p.1 i) then -r else r
  else s.zero
theorem allShifts (U : Conn s n) (a : Edge n) : T s (change s a U) = T s U := by
  funext i p q; simp only [T,change,liftSign,insensitive]

/-- Applies simultaneously to the Wilson polynomial, spectral sign on
    support, kernel projectors, Majorana matrix and ordered source tables.
    F consumes the entire corrected fundamental face field and *all*
    signed shifts. A charged spectator must be pulled back separately. -/
theorem sameInputs {Y : Type} (F : (Axis → Axis → X n → Two R) → (Axis → Op n R) → Y)
    (B : Face n) (U : Conn s n) (a : Edge n) :
    F (corrected s (shift B a) (change s a U)) (T s (change s a U)) =
    F (corrected s B U) (T s U) := by rw [samePlaquettes,allShifts]
theorem bijection {B C : Face n} (hB : Closed B) (hC : Closed C) (e : label B = label C) :
    ∃ a : Edge n, shift B a = C ∧ ∀ U : Conn s n, change s a (change s a U) = U ∧
      corrected s C (change s a U) = corrected s B U ∧ T s (change s a U) = T s U := by
  obtain ⟨a,rfl⟩ := (sameClass hB hC).mpr e
  exact ⟨a,rfl,fun U => ⟨involutive s a U,samePlaquettes s B U a,allShifts s U a⟩⟩
end Torus.Transport
#print axioms Torus.Transport.keepsSU
#print axioms Torus.Transport.wordChange
#print axioms Torus.Transport.squareSign
#print axioms Torus.Transport.samePlaquettes
#print axioms Torus.Transport.insensitive
#print axioms Torus.Transport.conjugation
#print axioms Torus.Transport.wordMatter
#print axioms Torus.Transport.allShifts
#print axioms Torus.Transport.sameInputs
#print axioms Torus.Transport.bijection
