import XuGap.CompleteExpansion

/-!
# Sum of the positive readings with the output lines optional
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] (U : Config n) (l a : List (Line n)) (x : Line n)

def optional := moment U 1 l a

theorem optional_nil : optional U [] a = pairedValue U a := rfl

theorem optional_step :
    optional U (x::l) a = optional U l a + optional U l (x::a) := by
  simp only [optional,moment,one_mul]

theorem optional_perm {b c : List (Line n)} (h : b.Perm c) :
    optional U l b = optional U l c := by
  induction l generalizing b c with
  | nil => exact value_perm U h
  | cons y ys ih =>
    rw [optional_step,optional_step,ih h,ih (h.cons y)]

theorem optional_rules : PairRules (optional U l) := by
  refine ⟨fun h => optional_perm U l h,?_⟩
  intro z b
  induction l generalizing b with
  | nil => exact value_twice U z b
  | cons y ys ih =>
    rw [optional_step,ih,zero_add]
    exact (optional_perm U ys
      (List.perm_middle (a := y) (l₁ := [z,z]) (l₂ := b)).symm).trans (ih (y::b))

variable {U} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem optional_nonneg : 0 ≤ optional U l a :=
  moment_nonneg l a e ha zero_le_one

theorem optional_cast :
    (optional U l a : ℂ) = original U (insertions 1 l (pairedBra a)) := by
  simpa only [optional,Complex.ofReal_one] using expansion 1 l a e ha

theorem optional_fill :
    (optional U l [] : ℂ) = original U (fill l) := by
  rw [optional_cast _ _ e ha,pairedBra,at_one]

#print axioms XuGap.OriginalMeasure.Occupied.Mass.optional
#print axioms XuGap.OriginalMeasure.Occupied.Mass.optional_nil
#print axioms XuGap.OriginalMeasure.Occupied.Mass.optional_step
#print axioms XuGap.OriginalMeasure.Occupied.Mass.optional_perm
#print axioms XuGap.OriginalMeasure.Occupied.Mass.optional_rules
#print axioms XuGap.OriginalMeasure.Occupied.Mass.optional_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.Mass.optional_cast
#print axioms XuGap.OriginalMeasure.Occupied.Mass.optional_fill

end XuGap.OriginalMeasure.Occupied.Mass
