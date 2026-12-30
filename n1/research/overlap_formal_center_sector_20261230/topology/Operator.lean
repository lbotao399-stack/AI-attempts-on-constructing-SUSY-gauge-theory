import Transport

/- Full finite operator formulas with the matrix summation order, Clifford
   data and spectral sign exposed. No inverse of the overlap operator. -/
set_option autoImplicit false
namespace Torus.Transport
variable {R : Type} [Add R] [Mul R] [Neg R] {n : Nat}
abbrev Row (n : Nat) (R : Type) := Idx n → R
structure Evaluation (n : Nat) (R : Type) where
  half : R
  indices : List (Idx n)
  gamma : Axis → Op n R
  chir : Op n R
  charge : Op n R
  signH : Op n R → Op n R

variable (s : Scalars R) (v : Evaluation n R)
def plus (M N : Op n R) : Op n R := fun x y => M x y + N x y
def minus (M N : Op n R) : Op n R := fun x y => M x y + -(N x y)
def scale (a : R) (M : Op n R) : Op n R := fun x y => a * M x y
def starOp (M : Op n R) : Op n R := fun x y => s.bar (M y x)
def times (M N : Op n R) : Op n R := fun x y =>
  v.indices.foldr (fun z u => M x z * N z y + u) s.zero

def ident : Op n R := fun x y =>
  if x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2 ∧ x.1 3 = y.1 3 ∧ x.2 = y.2
    then s.one else s.zero

def increment (t : Axis → Op n R) (i : Axis) : Op n R :=
  plus (minus (ident s) (scale v.half (plus (t i) (starOp s (t i)))))
       (times s v (v.gamma i) (scale v.half (minus (t i) (starOp s (t i)))))
def H (t : Axis → Op n R) : Op n R :=
  let z := increment s v t
  times s v v.chir
    (minus (plus (plus (z 0) (z 1)) (plus (z 2) (z 3))) (ident s))
def overlap (t : Axis → Op n R) : Op n R :=
  scale v.half (plus (ident s) (times s v v.chir (v.signH (H s v t))))
def majorana (t : Axis → Op n R) (m : R) : Op n R :=
  let d := overlap s v t
  times s v v.charge (plus d (scale m (minus (ident s) d)))

/-- Positive-exponent Berezin top coefficient by ordered pairing expansion.
    Removing the k-th partner of the first slot (zero-based in the tail)
    contributes (-1)^k. No inverse or massless normalization. -/
def partners {I : Type} : List I → List (I × Bool × List I)
  | [] => []
  | i::is => (i,false,is)::(partners is).map (fun z => (z.1,!z.2.1,i::z.2.2))
def pf {I : Type} (A : I → I → R) : Nat → List I → R
  | _, [] => s.one
  | 0, _::_ => s.zero
  | d+1, i::is =>
    (partners is).foldr (fun z b =>
      (if z.2.1 then -(A i z.1) else A i z.1) * pf A d z.2.2 + b) s.zero
/-- Ordered rows are first. The leading sign moves their anticommuting
    auxiliaries past the field factors of the preceding rows. -/
def border (M : Op n R) (r : List (Row n R)) :
    (Fin r.length ⊕ Idx n) → (Fin r.length ⊕ Idx n) → R
  | .inl _, .inl _ => s.zero
  | .inl i, .inr x => r.get i x
  | .inr x, .inl i => -(r.get i x)
  | .inr x, .inr y => M x y

def undivided (M : Op n R) (r : List (Row n R)) : R :=
  let entries := ((List.finRange r.length).map Sum.inl) ++ (v.indices.map Sum.inr)
  let p := pf s (border s M r) entries.length entries
  if (r.length * (r.length-1)/2)%2 = 1 then -p else p

theorem exactOperator (U : Conn s n) (a : Edge n) :
    H s v (T s (change s a U)) = H s v (T s U) ∧
    overlap s v (T s (change s a U)) = overlap s v (T s U) ∧
    majorana s v (T s (change s a U)) = majorana s v (T s U) := by
  rw [allShifts]; exact ⟨rfl,rfl,rfl⟩

theorem orderedSource (B : Face n) (U : Conn s n) (a : Edge n)
    (rows : (Axis → Axis → X n → Two R) → (Axis → Op n R) → List (Row n R)) (m : R) :
    undivided s v (majorana s v (T s (change s a U)) m)
      (rows (corrected s (shift B a) (change s a U)) (T s (change s a U))) =
    undivided s v (majorana s v (T s U) m) (rows (corrected s B U) (T s U)) := by
  rw [samePlaquettes,allShifts]
end Torus.Transport
#print axioms Torus.Transport.exactOperator
#print axioms Torus.Transport.orderedSource
