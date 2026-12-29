import XuGap.CompleteResponse
import XuGap.CompletePhysical

/-!
# The source derivative with the original orientation

The derivative of a complete reading keeps every optional output
pair. The empty reading gives the mass derivative of the vacuum
on the physical interval, with the source rescaling explicit.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) (p l a : List (Line n))

def slope := (p.map fun x => complete U m p l (x::a)).sum

theorem complete_derivative :
    HasDerivAt (fun t => complete U t p l a) (slope U m p l a) m := by
  have h := insertion_derivative ((original U).comp (insertions 1 l)) p (pairedBra a) m
  simpa only [slope,complete,response,pairedBra_cons,LinearMap.comp_apply,insertions_put] using h

variable {β : ℝ} {U m} (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem slope_nonneg (h : 0 ≤ m) : 0 ≤ slope U m p l a := by
  rw [slope]
  apply List.sum_nonneg
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  exact complete_nonneg p l (x::a) e ha h

theorem moment_derivative :
    HasDerivAt (fun t => moment U t p a) (slope U m p [] a) m := by
  have h := complete_derivative U m p [] a
  simp only [complete_no_output _ _ _ e ha] at h
  exact h

theorem vacuum_derivative (h₀ : 0 ≤ m) (h₁ : m ≤ 1) :
    HasDerivWithinAt (fun t => (vacuum U t).re) (slope U m (chargeBasis n) [] [])
      (Set.Icc (0:ℝ) 1) m := by
  apply (moment_derivative (m := m) (chargeBasis n) [] e ha).hasDerivWithinAt.congr
  · intro t ht
    rw [vacuum_polynomial e ha ht.1 ht.2,Complex.ofReal_re]
  · rw [vacuum_polynomial e ha h₀ h₁,Complex.ofReal_re]

theorem physical_response (h₀ : 0 ≤ m) (h₁ : m ≤ 1) :
    (1-m) * slope U m (chargeBasis n) [] [] =
      ((chargeBasis n).map fun x => (fieldKet U m (pairedBra [x])).re).sum := by
  rw [slope,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [complete_no_output _ _ _ e ha,physical_moment e ha h₀ h₁,Complex.ofReal_re]
  simp

#print axioms XuGap.OriginalMeasure.Occupied.Mass.slope
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_derivative
#print axioms XuGap.OriginalMeasure.Occupied.Mass.slope_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.Mass.moment_derivative
#print axioms XuGap.OriginalMeasure.Occupied.Mass.vacuum_derivative
#print axioms XuGap.OriginalMeasure.Occupied.Mass.physical_response

end XuGap.OriginalMeasure.Occupied.Mass
