import ThermalWords.ChargedContraction
import ThermalWords.SharpMinors
import ThermalWords.Size
import ThermalWords.MassTrace

/-! A unit bound for every coordinate monomial and the exact pair count as a Lipschitz constant. No factorial loss occurs. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2VacuumSign XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
open XuGap.OriginalMeasure
variable {S T : Op n} {k : ℕ}

theorem mon_value (S : Op n) (l : List (Slot n)) :
    berezinOf (charge*S) (mon l) = value (coordinates S) (slotOrder n ∘ l.get) := by
  rw [berezinOf_mon]
  exact source_coordinates S l.get

theorem slots_ne (n : ℕ) [NeZero n] : slotCount n ≠ 0 := by
  rw [slotCount_eq]
  exact Nat.mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne n))

theorem mon_bound (h : ‖S‖ ≤ 1) (l : List (Slot n)) :
    ‖berezinOf (charge*S) (mon l)‖ ≤ 1 := by
  haveI : NeZero (slotCount n) := ⟨slots_ne n⟩
  rw [mon_value]
  exact minor_bound (skewPart_skew _) ((coordinates_bound _).trans h) _

theorem mon_lipschitz (h : ‖S‖ ≤ 1) (g : ‖T‖ ≤ 1) (l : List (Slot n)) :
    ‖berezinOf (charge*S) (mon l) - berezinOf (charge*T) (mon l)‖ ≤
      (((slotCount n - l.length)/2 : ℕ) : ℝ) * ‖S-T‖ := by
  haveI : NeZero (slotCount n) := ⟨slots_ne n⟩
  rw [mon_value,mon_value]
  refine (minor_lipschitz (skewPart_skew _) ((coordinates_bound _).trans h)
    (skewPart_skew _) ((coordinates_bound _).trans g) _).trans ?_
  exact mul_le_mul_of_nonneg_left (coordinates_diff S T) (by positivity)

theorem mon_size (l : List (Slot n)) :
    Size (fun _ => mon l) (pairCount n : ℝ) := by
  have e := double_count n
  constructor
  · positivity
  · intro U S hS
    have q : 1 ≤ pairCount n := by have := slots_ne n; omega
    exact (mon_bound hS l).trans (by exact_mod_cast q)
  · intro U S T hS hT
    refine (mon_lipschitz hS hT l).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast (by omega : (slotCount n - l.length)/2 ≤ pairCount n)

theorem vacuum_size (n : ℕ) [NeZero n] :
    Size (1 : Config n → Obs n) (pairCount n:ℝ) := by
  simpa only [mon,List.map_nil,List.prod_nil] using mon_size (n:=n) []

#print axioms ThermalWords.mon_value
#print axioms ThermalWords.slots_ne
#print axioms ThermalWords.mon_bound
#print axioms ThermalWords.mon_lipschitz
#print axioms ThermalWords.mon_size
#print axioms ThermalWords.vacuum_size

end ThermalWords
end
