import Std

/-!
An exact supplier for the projectively flat Pauli wraps.
The spin character has a minus sign on each of the four outgoing cuts.
-/

namespace TorusFlat

/-- Coordinate periods in order 12, 13, 14, 23, 24, 34. -/
structure Label where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  deriving Repr, DecidableEq

def parity (b : Label) : Bool := xor (xor (b.a && b.f) (b.b && b.e)) (b.c && b.d)

def trivial : Label := ⟨false, false, false, false, false, false⟩

/-- The commutator pairing on Pauli lifts modulo their center. -/
abbrev V := Bool × Bool

def pair (x y : V) : Bool := xor (x.1 && y.2) (x.2 && y.1)

def O : V := (false, false)
def I : V := (true, false)
def J : V := (false, true)
def K : V := (true, true)

structure Wrap where
  x : V
  y : V
  z : V
  w : V
  deriving Repr, DecidableEq

def periods (u : Wrap) : Label :=
  ⟨pair u.x u.y, pair u.x u.z, pair u.x u.w,
   pair u.y u.z, pair u.y u.w, pair u.z u.w⟩

/-- Pivot on one anticommuting pair (if any) and set it equal to (I,J). -/
def chooseWrap (b : Label) : Wrap :=
  if b.a then ⟨I, J, (b.d, b.b), (b.e, b.c)⟩
  else if b.b then ⟨I, (b.d, b.a), J, (b.f, b.c)⟩
  else if b.c then ⟨I, (b.e, b.a), (b.f, b.b), J⟩
  else if b.d then ⟨(b.b, b.a), I, J, (b.f, b.e)⟩
  else if b.e then ⟨(b.c, b.a), I, (b.f, b.d), J⟩
  else if b.f then ⟨(b.c, b.b), (b.e, b.d), I, J⟩
  else ⟨O, O, O, O⟩

theorem realize (b : Label) : parity b = false → periods (chooseWrap b) = b := by
  rcases b with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

theorem plucker (u : Wrap) : parity (periods u) = false := by
  rcases u with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> decide +kernel

theorem even_iff_flat (b : Label) : parity b = false ↔ ∃ u : Wrap, periods u = b := by
  constructor
  · exact fun h => ⟨chooseWrap b, realize b h⟩
  · rintro ⟨u, rfl⟩
    exact plucker u

/-- True means that the spin times color sign on this seam is negative. -/
def ap (color wrap : V) : Bool := !(pair color wrap)

def periodic (u : Wrap) (color : V) : Bool :=
  !(ap color u.x || ap color u.y || ap color u.z || ap color u.w)

def colors : List V := [I, J, K]

def periodicCount (u : Wrap) : Nat := (colors.filter (periodic u)).length

/-- The six bits are a graph cut in the four axes, allowing the empty cut. -/
def cut (b : Label) : Bool :=
  (b.d == xor b.a b.b) && (b.e == xor b.a b.c) && (b.f == xor b.b b.c)

def constantNoncentral (u : Wrap) : Bool :=
  (u.x != O) && (u.x == u.y) && (u.x == u.z) && (u.x == u.w)

set_option maxHeartbeats 400000 in
theorem classify (u : Wrap) :
    periodicCount u =
      if periods u = trivial then (if constantNoncentral u then 2 else 0)
      else if cut (periods u) then 1 else 0 := by
  rcases u with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> decide +kernel

theorem nonzero_criterion (u : Wrap) (h : periods u ≠ trivial) :
    periodicCount u = 1 ↔ cut (periods u) = true := by
  rw [classify, if_neg h]
  cases cut (periods u) <;> decide +kernel

theorem same_zero_flux :
    periods ⟨I,I,I,I⟩ = periods ⟨O,O,O,O⟩ ∧
    periodicCount ⟨I,I,I,I⟩ = 2 ∧ periodicCount ⟨O,O,O,O⟩ = 0 := by decide +kernel


theorem no_periodic_iff (u : Wrap) :
    periodicCount u = 0 ↔
      ∀ v ∈ colors, (ap v u.x || ap v u.y || ap v u.z || ap v u.w) = true := by
  simp only [periodicCount, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      periodic, Bool.not_eq_false, Bool.not_eq_true']

theorem noncut_AP (u : Wrap) (h : cut (periods u) = false) :
    ∀ v ∈ colors, (ap v u.x || ap v u.y || ap v u.z || ap v u.w) = true := by
  have h₀ : periods u ≠ trivial := by
    intro he
    rw [he] at h
    contradiction
  apply (no_periodic_iff u).mp
  rw [classify, if_neg h₀, h]
  rfl

def bits : List Bool := [false, true]
def labels : List Label :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
  bits.flatMap fun d => bits.flatMap fun e => bits.flatMap fun f =>
    [⟨a,b,c,d,e,f⟩]

theorem mem_labels (b : Label) : b ∈ labels := by
  rcases b with ⟨a,b,c,d,e,f⟩
  have h (x : Bool) : x ∈ bits := by cases x <;> decide +kernel
  unfold labels
  refine List.mem_flatMap.mpr ⟨a, h a, ?_⟩
  refine List.mem_flatMap.mpr ⟨b, h b, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, h c, ?_⟩
  refine List.mem_flatMap.mpr ⟨d, h d, ?_⟩
  refine List.mem_flatMap.mpr ⟨e, h e, ?_⟩
  exact List.mem_flatMap.mpr ⟨f, h f, by simp⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem counts :
    labels.Nodup ∧ labels.length = 64 ∧
    (labels.filter parity).length = 28 ∧
    (labels.filter (fun b => !(parity b) && cut b && b != trivial)).length = 7 ∧
    (labels.filter (fun b => !(parity b) && !(cut b))).length = 28 := by decide +kernel

/- Over Gaussian integers in Cartesian coordinates. -/
namespace Pauli

abbrev GI := Int × Int
def sum (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
def prod (x y : GI) : GI := (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)
def conj (x : GI) : GI := (x.1, -x.2)
def opp (x : GI) : GI := (-x.1, -x.2)

structure Mat where
  a : GI
  b : GI
  c : GI
  d : GI
  deriving Repr, DecidableEq

def mul (p q : Mat) : Mat :=
  ⟨sum (prod p.a q.a) (prod p.b q.c), sum (prod p.a q.b) (prod p.b q.d),
   sum (prod p.c q.a) (prod p.d q.c), sum (prod p.c q.b) (prod p.d q.d)⟩

def dagger (p : Mat) : Mat := ⟨conj p.a, conj p.c, conj p.b, conj p.d⟩

def det (p : Mat) : GI := sum (prod p.a p.d) (opp (prod p.b p.c))

def sign (b : Bool) (p : Mat) : Mat :=
  if b then ⟨opp p.a, opp p.b, opp p.c, opp p.d⟩ else p

def unit : Mat := ⟨(1,0), (0,0), (0,0), (1,0)⟩

/-- Fundamental representatives 1, -iσ₁, -iσ₂, -iσ₃. -/
def lift : V → Mat
  | (false,false) => unit
  | (true,false) => ⟨(0,0), (0,-1), (0,-1), (0,0)⟩
  | (false,true) => ⟨(0,0), (-1,0), (1,0), (0,0)⟩
  | (true,true) => ⟨(0,-1), (0,0), (0,0), (0,1)⟩

theorem special_unitary (s : Bool) (v : V) :
    let p := sign s (lift v)
    det p = (1,0) ∧ mul p (dagger p) = unit ∧ mul (dagger p) p = unit := by
  rcases v with ⟨x,y⟩
  cases s <;> cases x <;> cases y <;> decide +kernel

theorem face (x y : V) :
    mul (mul (mul (lift x) (lift y)) (dagger (lift x))) (dagger (lift y)) =
    sign (pair x y) unit := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Conjugating the color generator by either lift, including the spin minus. -/
theorem seam (s : Bool) (v c : V) :
    let p := sign s (lift v)
    sign true (mul (mul p (lift c)) (dagger p)) = sign (ap c v) (lift c) := by
  rcases v with ⟨a,b⟩
  rcases c with ⟨d,e⟩
  cases s <;> cases a <;> cases b <;> cases d <;> cases e <;> decide +kernel

end Pauli

end TorusFlat

#print axioms TorusFlat.realize
#print axioms TorusFlat.plucker
#print axioms TorusFlat.even_iff_flat
#print axioms TorusFlat.classify
#print axioms TorusFlat.nonzero_criterion
#print axioms TorusFlat.same_zero_flux
#print axioms TorusFlat.no_periodic_iff
#print axioms TorusFlat.noncut_AP
#print axioms TorusFlat.mem_labels
#print axioms TorusFlat.counts
#print axioms TorusFlat.Pauli.special_unitary
#print axioms TorusFlat.Pauli.face
#print axioms TorusFlat.Pauli.seam
