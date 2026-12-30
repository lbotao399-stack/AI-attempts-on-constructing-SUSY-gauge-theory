import Majorana

/-! Oriented top exterior coefficient by deleting the chosen slots.
    This is an exact finite definition, exponential in the number of slots. -/
set_option autoImplicit false
namespace Majorana1655
variable {I R : Type} [Add R] [Sub R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1]

structure Choice (I : Type) where
  odd : Bool
  slot : I
  rest : List I

def choices : List I → List (Choice I)
  | [] => []
  | x::xs => ⟨false,x,xs⟩ :: (choices xs).map fun c => ⟨!c.odd,c.slot,x::c.rest⟩

def signed (flip : Bool) (w : R) : R := if flip then -w else w

def empty : (d : Nat) → Expansion R d
  | 0 => .leaf 0
  | d+1 => .edge 0 0 (empty d)

def combine {d : Nat} (v : List (Expansion R d)) : Expansion R d :=
  v.foldr Expansion.plus (empty d)

/-- Expands the ordered complement Pfaffian. Initially d = half the number
of remaining coordinates. A mismatch in cardinality gives the zero sum. -/
def minor (A C : I → I → R) : (d : Nat) → List I → R → Expansion R d
  | 0, [], w => .leaf w
  | 0, _::_, _ => .leaf 0
  | d+1, [], _ => empty (d+1)
  | d+1, x::xs, w =>
    combine ((choices xs).map fun c =>
      .edge (A x c.slot) (C x c.slot) (minor A C d c.rest (signed c.odd w)))

/-- For b ordered rows and 2d+b coordinates. left=true puts each odd
source to the left of its field and collects the sources first. -/
def ordered (left : Bool) (A C : I → I → R) (d : Nat) :
    List (I → R) → List I → R → Expansion R d
  | [], xs, w => minor A C d xs w
  | row::rows, xs, w =>
    combine ((choices xs).map fun c =>
      ordered left A C d rows c.rest
        (signed (xor c.odd (left && (rows.length % 2 == 1))) (w * row c.slot)))

def numerator (left : Bool) (A C : I → I → R) (d : Nat)
    (rows : List (I → R)) (xs : List I) : Expansion R d :=
  ordered left A C d rows xs 1

theorem ordered_transform (L : Laws R) (left : Bool) (A C : I → I → R) (d : Nat)
    (rows : List (I → R)) (xs : List I) (g : Nat → R) :
    mass (numerator left A C d rows xs) g =
    saturation (numerator left A C d rows xs) (fun j => diffs (d-j) g j) :=
  mass_transform L _ _

theorem ordered_first (L : Laws R) (left : Bool) (A C : I → I → R) (d : Nat)
    (rows : List (I → R)) (xs : List I) :
    let p := numerator left A C d rows xs
    mass p (unitAt 1) + copies d (mass p (unitAt 0)) = saturation p (unitAt 1) :=
  first_test L _

omit [Add R] [Sub R] in
/-- Transport at the last algebraic interface. This requires equality of
the actual input entries and the transported rows, including their order. -/
theorem transported (left : Bool) (A A' C : I → I → R) (d : Nat)
    (rows rows' : List (I → R)) (xs : List I) (he : ∀ i j, A' i j = A i j)
    (hr : rows' = rows) :
    numerator left A' C d rows' xs = numerator left A C d rows xs := by
  rw [funext fun i => funext (he i), hr]

/- Small explicit signed skew pencils. Only the upper triangle is used.
Four slots with C12=C34=1 and A34=1 have one missing pair. -/
def jPair (i j : Nat) : Int :=
  if i / 2 == j / 2 then (if j > i then 1 else if j < i then -1 else 0) else 0

def oneMissing (i j : Nat) : Int := if i < 2 then 0 else jPair i j

def slot (i j : Nat) : Int := if j=i then 1 else 0

def model (left : Bool) (d : Nat) (v : List Nat) :=
  numerator left oneMissing jPair d (v.map slot) [0,1,2,3]

theorem pole_example :
    mass (model true 2 []) (unitAt 0) = 0 ∧
    mass (model true 2 []) (unitAt 1) = 1 ∧
    mass (model true 1 [0,1]) (unitAt 0) = -1 ∧
    mass (model false 1 [0,1]) (unitAt 0) = 1 ∧
    mass (model true 1 [0,1]) (unitAt 1) = 0 ∧
    saturation (model true 1 [0,1]) (unitAt 1) = -1 ∧
    mass (model true 1 [1,0]) (unitAt 0) = 1 ∧
    mass (model true 1 [0,0]) (unitAt 0) = 0 ∧
    mass (model true 1 [0,2]) (unitAt 0) = 0 := by decide

/-- Higher nullity can remove even the leading *allowed* coefficient. -/
theorem extra_pairs :
    let z := fun (_ _ : Nat) => (0:Int)
    let v := numerator true z jPair 3 [] [0,1,2,3,4,5]
    mass v (unitAt 0) = 0 ∧ mass v (unitAt 1) = 0 ∧ mass v (unitAt 3) = 1 ∧
    saturation v (unitAt 3) = 1 ∧
    mass (numerator true z jPair 0 ([0,1,2,3,4,5].map slot) [0,1,2,3,4,5])
      (unitAt 0) = -1 := by
  decide

end Majorana1655
