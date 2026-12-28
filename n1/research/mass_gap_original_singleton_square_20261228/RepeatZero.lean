import XuGap.OriginalSquare

/-!
# Symmetric word weights which vanish on repetitions
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X : Type*}

structure repeatZero (F : List X → ℂ) : Prop where
  perm : ∀ {a b}, List.Perm a b → F a = F b
  zero : ∀ x a, F (x::x::a) = 0

variable {F G : List X → ℂ}

theorem repeatZero.add (hf : repeatZero F) (hg : repeatZero G) :
    repeatZero (fun l => F l + G l) where
  perm h := by rw [hf.perm h,hg.perm h]
  zero x l := by rw [hf.zero,hg.zero,zero_add]

theorem repeatZero.pre (hf : repeatZero F) (x : X) :
    repeatZero (fun l => F (x::l)) where
  perm h := hf.perm (.cons x h)
  zero y l := by
    have h : List.Perm (x::y::y::l) (y::y::x::l) :=
      (List.Perm.swap y x _).trans (.cons _ (.swap y x _))
    rw [hf.perm h,hf.zero]

theorem repeatZero.flip (hf : repeatZero F) (x y : X) (l : List X) :
    F (x::y::l) = F (y::x::l) := hf.perm (.swap y x _)

def admitPair (P : List X → ℂ) (x : X) (l : List X) := P l + P (x::l)

def admitBoth (F : List X → ℂ) (x y : X) (l : List X) :=
  F l + F (x::l) + F (y::l) + F (x::y::l)

theorem repeatZero.pair (hf : repeatZero F) (x : X) :
    repeatZero (admitPair F x) := hf.add (hf.pre x)

theorem repeatZero.both (hf : repeatZero F) (x y : X) :
    repeatZero (admitBoth F x y) :=
  ((hf.add (hf.pre x)).add (hf.pre y)).add ((hf.pre x).pre y)

end XuGap

#print axioms XuGap.repeatZero.add
#print axioms XuGap.repeatZero.pre
#print axioms XuGap.repeatZero.flip
#print axioms XuGap.repeatZero.pair
#print axioms XuGap.repeatZero.both
