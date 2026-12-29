import XuGap.RetainedForms

/-!
# Complete, single and partner slots for a bounded measurable family
-/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω J : Type} [MeasurableSpace Ω] {n : ℕ}

def RegularLine (x : Ω → Line n) :=
  (∀ i, Limited (fun w => (x w).row i)) ∧ Limited (fun w => (x w).sign)

variable {x : Ω → Line n} {a : Ω → Bra (Slot n)}

theorem RegularLine.partner_limited (hx : RegularLine x) (i : Slot n) :
    Limited (fun w => partner (x w).row i) := by
  simp only [partner,Matrix.vecMul,dotProduct]
  exact limited_sum _ _ (fun j => (hx.1 j).conjugate.times (limited_const _))

theorem Tame.first (ha : Tame a) (hx : RegularLine x) :
    Tame (fun w => centered charge (x w).row (a w)) :=
  Tame.vary (centered charge) ha hx.1

theorem Tame.second (ha : Tame a) (hx : RegularLine x) :
    Tame (fun w => centered charge (partner (x w).row) (a w)) :=
  Tame.vary (centered charge) ha (f := fun w => partner (x w).row) hx.partner_limited

theorem Tame.both (ha : Tame a) (hx : RegularLine x) :
    Tame (fun w => (x w).put (a w)) := by
  have h := ((ha.first hx).second hx).scale ((limited_const (-1)).times hx.2)
  simpa only [Line.put_apply,neg_one_mul] using h

variable {y : Ω → J → Line n} (hy : ∀ i, RegularLine (fun w => y w i))
include hy

theorem tame_pairs (j : List J) :
    Tame (fun w => pairedBra (j.map (y w))) := by
  induction j with
  | nil => exact tame_fixed 1
  | cons i is ih => exact ih.both (hy i)

theorem tame_product (l : List J) (ha : Tame a) :
    Tame (fun w => insertions 1 (l.map (y w)) (a w)) := by
  induction l with
  | nil => exact ha
  | cons i is ih =>
    simp only [List.map_cons,step,one_smul]
    exact ih.plus (ih.both (hy i))

#print axioms XuGap.OriginalMeasure.Occupied.Mass.RegularLine
#print axioms XuGap.OriginalMeasure.Occupied.Mass.RegularLine.partner_limited
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Tame.first
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Tame.second
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Tame.both
#print axioms XuGap.OriginalMeasure.Occupied.Mass.tame_pairs
#print axioms XuGap.OriginalMeasure.Occupied.Mass.tame_product

end XuGap.OriginalMeasure.Occupied.Mass
