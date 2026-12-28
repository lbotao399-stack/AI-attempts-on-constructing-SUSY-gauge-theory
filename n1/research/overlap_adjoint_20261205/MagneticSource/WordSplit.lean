import WordTwo

/-!
# The actual two leading forms before all errors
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

variable {u v w t : Fields n}


theorem twoPair_row (o : Ordered Z) (T : BandSlope d)
    (p : u ∈ missing d.F) (a : v ∈ missing d.F) (b : w ∈ missing d.F) (c : t ∈ missing d.F)
    (x : TwoSlot n) (Q : List (TwoSlot n)) :
    wordRead Z [u,v,w,t] (wordTimes (asWords [x]) (asWords Q)) =
      Z.D.det * twoPair d [x] Q u v w t := by
  induction Q with
  | nil => simp [asWords,wordTimes,wordRead,twoPair,twoForm]
  | cons y Q ih =>
    rw [show y::Q = [y]++Q from rfl,asWords_append,right_add_read,
      twoPair_right,mul_add,twoPair_single o T p a b c,ih]

theorem twoPair_read (o : Ordered Z) (T : BandSlope d)
    (p : u ∈ missing d.F) (a : v ∈ missing d.F) (b : w ∈ missing d.F) (c : t ∈ missing d.F)
    (P Q : List (TwoSlot n)) :
    wordRead Z [u,v,w,t] (wordTimes (asWords P) (asWords Q)) =
      Z.D.det * twoPair d P Q u v w t := by
  induction P with
  | nil => simp [asWords,wordTimes,wordRead,twoPair,twoForm]
  | cons x P ih =>
    rw [show x::P = [x]++P from rfl,asWords_append,times_append_left,wordRead_add,
      twoPair_left,mul_add,twoPair_row o T p a b c,ih]

theorem short_four (o : Ordered Z) (T : BandSlope d)
    (p : u ∈ missing d.F) (a : v ∈ missing d.F) (b : w ∈ missing d.F) (c : t ∈ missing d.F)
    (P Q : List (TwoSlot n)) {z : Increments n} (L : z.first = asWords P)
    (R : z.second = asWords Q) (k : ℕ) :
    wordRead Z [u,v,w,t] (z.source k) =
      Z.D.det * twoPair d P Q u v w t + wordRead Z [u,v,w,t] (z.rest k) := by
  rw [Increments.source,exact_marked_read,Increments.rest]
  exact congrArg (· + _) (by rw [L,R,twoPair_read o T p a b c])

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.twoPair_row
#print axioms XuGap.MagneticGrid.twoPair_read
#print axioms XuGap.MagneticGrid.short_four
