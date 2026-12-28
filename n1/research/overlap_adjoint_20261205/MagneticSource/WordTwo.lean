import WordTop

/-!
# The six-term reading after summing both short lists
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}
open Matrix
variable {m : ℕ} {Z : Reading d m}

abbrev TwoSlot (n : ℕ) := ℂ × Source n × Source n

def asWords (P : List (TwoSlot n)) : WordSum n :=
  P.map fun x => (x.1,[x.2.1,x.2.2])

def shortRead (d : Band U B) (x : TwoSlot n) (u v : Fields n) :=
  x.1 * minorPair (particle d u) (particle d v) (topSlot x.2.1) (topSlot x.2.2)

def twoForm (d : Band U B) (P : List (TwoSlot n)) (u v : Fields n) :=
  (P.map fun x => shortRead d x u v).sum

def twoPair (d : Band U B) (f g : List (TwoSlot n)) (u v w t : Fields n) :=
  twoForm d f u v * twoForm d g w t + twoForm d f w t * twoForm d g u v -
    (twoForm d f u w * twoForm d g v t + twoForm d f v t * twoForm d g u w) +
    (twoForm d f u t * twoForm d g v w + twoForm d f v w * twoForm d g u t)

variable {u v w t : Fields n}

omit [NeZero n] in
theorem asWords_append (P Q : List (TwoSlot n)) :
    asWords (P++Q) = asWords P ++ asWords Q := by simp [asWords]

theorem twoForm_append (d : Band U B) (P Q : List (TwoSlot n)) (u v : Fields n) :
    twoForm d (P++Q) u v = twoForm d P u v + twoForm d Q u v := by simp [twoForm]

theorem twoPair_left (d : Band U B) (P Q R : List (TwoSlot n)) (u v w t : Fields n) :
    twoPair d (P++Q) R u v w t = twoPair d P R u v w t + twoPair d Q R u v w t := by
  simp only [twoPair,twoForm_append]
  ring

theorem twoPair_right (d : Band U B) (P Q R : List (TwoSlot n)) (u v w t : Fields n) :
    twoPair d R (P++Q) u v w t = twoPair d R P u v w t + twoPair d R Q u v w t := by
  simp only [twoPair,twoForm_append]
  ring

theorem twoPair_single (o : Ordered Z) (T : BandSlope d)
    (p : u ∈ missing d.F) (a : v ∈ missing d.F) (b : w ∈ missing d.F) (c : t ∈ missing d.F)
    (x y : TwoSlot n) :
    wordRead Z [u,v,w,t] (wordTimes (asWords [x]) (asWords [y])) =
      Z.D.det * twoPair d [x] [y] u v w t := by
  simp only [asWords,wordTimes,wordRead,List.flatMap_cons,List.flatMap_nil,List.map_cons,
    List.map_nil,List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,add_zero,
    List.append_nil,marked_mixed_four o T p a b c,fourMinors,twoPair,twoForm,shortRead]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.asWords_append
#print axioms XuGap.MagneticGrid.twoForm_append
#print axioms XuGap.MagneticGrid.twoPair_left
#print axioms XuGap.MagneticGrid.twoPair_right
#print axioms XuGap.MagneticGrid.twoPair_single
