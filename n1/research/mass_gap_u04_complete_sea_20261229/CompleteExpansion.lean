import XuGap.CompleteProduct

/-!
# Positive expansion over every microscopic occurrence

The term choosing a subset of the input list appends its complete
signed lines and multiplies by the corresponding power of the mass.
Self intersections are kept and vanish by the actual nilpotence.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] (U : Config n)
    (m : ℝ) (l a : List (Line n))

def moment (U : Config n) (m : ℝ) : List (Line n) → List (Line n) → ℝ
  | [], b => pairedValue U b
  | x::xs, b => moment U m xs b + m * moment U m xs (x::b)

theorem unperturbed : moment U 0 l a = pairedValue U a := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [moment,zero_mul,add_zero,ih]

variable {U} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem expansion :
    (moment U m l a : ℂ) = original U (insertions (m:ℂ) l (pairedBra a)) := by
  induction l generalizing a with
  | nil => exact value_cast e ha a
  | cons x xs ih =>
    rw [moment,Complex.ofReal_add,Complex.ofReal_mul,ih,ih,pairedBra_cons,insertions_put,
      step,map_add,map_smul,smul_eq_mul]

variable {m}

theorem moment_nonneg (hm : 0 ≤ m) : 0 ≤ moment U m l a := by
  induction l generalizing a with
  | nil => exact paired_nonnegative e ha a
  | cons x xs ih =>
    rw [moment]
    exact add_nonneg (ih a) (mul_nonneg hm (ih (x::a)))

theorem moment_mono {s : ℝ} (hs : 0 ≤ s) (hm : s ≤ m) :
    moment U s l a ≤ moment U m l a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [moment,moment]
    exact add_le_add (ih a)
      (mul_le_mul hm (ih (x::a)) (moment_nonneg xs (x::a) e ha hs) (hs.trans hm))

theorem moment_one : moment U 1 (chargeBasis n) [] = 1 := by
  apply Complex.ofReal_injective
  rw [expansion _ _ _ e ha,Complex.ofReal_one,pairedBra,at_one,normalized_fill U e]

theorem moment_bound (hm : 0 ≤ m) (hs : m ≤ 1) :
    moment U m (chargeBasis n) [] ≤ 1 :=
  (moment_mono _ _ e ha hm hs).trans_eq (moment_one e ha)

#print axioms XuGap.OriginalMeasure.Occupied.Mass.moment
#print axioms XuGap.OriginalMeasure.Occupied.Mass.unperturbed
#print axioms XuGap.OriginalMeasure.Occupied.Mass.expansion
#print axioms XuGap.OriginalMeasure.Occupied.Mass.moment_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.Mass.moment_mono
#print axioms XuGap.OriginalMeasure.Occupied.Mass.moment_one
#print axioms XuGap.OriginalMeasure.Occupied.Mass.moment_bound

end XuGap.OriginalMeasure.Occupied.Mass
