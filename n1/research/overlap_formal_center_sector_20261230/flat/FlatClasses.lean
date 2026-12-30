import FlatOperator
open FlatOperator

/- A period is one of 1,I,J,K modulo its central sign. The labels 0,1,2,3
   refer to those four elements. A sign bit of true means minus one.
   The analytical bridge in README.md identifies these characters and
   converts their multiplicities to full four-spin nullities. -/
namespace FlatClasses

abbrev Lift := Fin 4

def anti (x y : Lift) : Bool := x != 0 && y != 0 && x != y

def parity (a b c d : Lift) : Bool :=
  (anti a b && anti c d) ^^ (anti a c && anti b d) ^^ (anti a d && anti b c)

def trivial (a b c d : Lift) : Bool :=
  !(anti a b || anti a c || anti a d || anti b c || anti b d || anti c d)

/-- Nontrivial cut criterion in the nonzero branch. The three triangles
    at the first vertex generate the full cycle space. -/
def cut (a b c d : Lift) : Bool :=
  ((anti a b ^^ anti a c) == anti b c) &&
  ((anti a b ^^ anti a d) == anti b d) &&
  ((anti a c ^^ anti a d) == anti c d)

def periodic (x a b c d : Lift) : Bool :=
  anti x a && anti x b && anti x c && anti x d

def neutralCount (a b c d : Lift) : Nat :=
  (periodic 1 a b c d).toNat + (periodic 2 a b c d).toNat +
  (periodic 3 a b c d).toNat

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem allFour :
    ∀ a b c d : Lift,
      parity a b c d = false ∧
      neutralCount a b c d =
        (if trivial a b c d then
           if a != 0 && a == b && a == c && a == d then 2 else 0
         else if cut a b c d then 1 else 0) := by
  decide +kernel

def liftQ (a : Lift) (s : Bool) : Q8 :=
  ⟨s, a == 1 || a == 3, a == 2 || a == 3⟩

theorem noCentralMove :
    ∀ (x y : Lift) (s t : Bool),
      prodQ (liftQ x s) (liftQ y t) =
        central (anti x y) (prodQ (liftQ y t) (liftQ x s)) := by
  decide +kernel

theorem colorSign :
    ∀ (x : Lift) (s : Bool) (j : Color),
      adMinus (liftQ x s) j = anti j.succ x := by decide +kernel

def wrapQ (a b c d : Lift) (s : Axis → Bool) : Wrap :=
  fun μ => liftQ (match μ.val with | 0 => a | 1 => b | 2 => c | _ => d) (s μ)

theorem cancelPeriodic (a b c d : Lift) (s : Axis → Bool) (j : Color) :
    cancels (wrapQ a b c d s) j ↔ periodic j.succ a b c d = true := by
  simp only [cancels, wrapQ, colorSign, periodic, Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
  · rintro ⟨⟨⟨h0,h1⟩, h2⟩,h3⟩ μ
    have h : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := (by decide : ∀ t : Axis, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) μ
    rcases h with h|h|h|h <;> subst μ
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-- Supply a spin embedding directly to the signed shift operator. -/
theorem cutKernel {K : Type} {n : Nat} (S : Scalars K)
    {a b c d : Lift} {s : Axis → Bool} {z : Twist n} {pol : Op K n → Op K n}
    (H : Spectral S (hermitian S (wrapQ a b c d s) z)
      (pol (hermitian S (wrapQ a b c d s) z)))
    (nc : trivial a b c d = false) (hp : cut a b c d = true) :
    ∃ j : Color, ∀ v : Spin → K, overlap S pol (wrapQ a b c d s) z
      (uniform (four S j v)) = null S := by
  have f := (allFour a b c d).2
  simp [nc,hp,neutralCount] at f
  suffices W : ∃ j : Color, periodic j.succ a b c d = true by
    obtain ⟨j,hj⟩ := W
    exact ⟨j, four_zero S H ((cancelPeriodic a b c d s j).mpr hj)⟩
  by_cases f1 : periodic 1 a b c d = true
  · exact ⟨0,f1⟩
  by_cases f2 : periodic 2 a b c d = true
  · exact ⟨1,f2⟩
  by_cases f3 : periodic 3 a b c d = true
  · exact ⟨2,f3⟩
  simp [f1,f2,f3] at f

/-- A combined character can hit the origin exactly when all four
    adjoint signs match the spin signs. A temporal sign alone differs. -/
def spinMatches (x a b c d : Lift) (s : Bool × Bool × Bool × Bool) : Bool :=
  (anti x a == s.1) && (anti x b == s.2.1) &&
  (anti x c == s.2.2.1) && (anti x d == s.2.2.2)

theorem spinSensitive :
    spinMatches 3 1 1 2 2 (true,true,true,true) = true ∧
    spinMatches 3 1 1 2 2 (false,false,false,true) = false ∧
    spinMatches 2 0 0 0 1 (false,false,false,true) = true ∧
    neutralCount 0 0 0 1 = 0 := by decide

#print axioms allFour
#print axioms noCentralMove
#print axioms colorSign
#print axioms cancelPeriodic
#print axioms cutKernel
#print axioms spinSensitive
end FlatClasses
