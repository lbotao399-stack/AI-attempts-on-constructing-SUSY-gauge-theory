import XuGap.OrderedConjugation
import XuGap.CenteredEquation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Fixing the partner transformation by the actual unit-mass orientation
-/

variable {n k : ℕ}

theorem charge_real : (charge (n := n)).map conj = charge := by
  ext i j
  simp only [Matrix.map_apply,charge,liftSpin,charge_entries]
  split
  · generalize i.2.1 = a
    generalize j.2.1 = b
    fin_cases a <;> fin_cases b <;> simp
  · exact map_zero _

theorem charge_fixed : (slotSwap n).fixed charge := by
  rw [charge_factor]
  exact (slotSwap n).fixed_prod ((slotSwap n).fixed_neg fixed_J)
    (fixed_lift gradingSpin real_grading)

variable [NeZero n]

theorem spin_orientation (e : Even n) : (liftSpin (n := n) spinJ).det = 1 := by
  have h := paired_congruence (charge_fixed (n := n))
  rw [charge_real] at h
  have t := vacuum_congruence charge (liftSpin spinJ) (skew_lifted_charge n)
  rwa [h,charge_orientation e,one_mul,eq_comm] at t

theorem conjugate_field (U : Config n) {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (m : ℝ) (f : Fin k → Test (Slot n)) :
    fieldWord U m k (partner ∘ f) = conj (fieldWord U m k f) := by
  have h := source_congruence ((majoranaMatrix U m).map conj) (liftSpin spinJ)
    (remains_skew (skew_majorana β U m ha)) (fun i j => conj (f i j))
  rw [paired_congruence (fixed_majorana β U m ha),spin_orientation e,mul_one,
    ← conjugate_source (majoranaMatrix U m) f] at h
  exact h

theorem conjugate_blade (U : Config n) {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (f : Fin k → Test (Slot n)) :
    original U (blade (partner ∘ f)) = conj (original U (blade f)) := by
  rw [original,field_read,field_read,conjugate_field U e ha]

#print axioms XuGap.OriginalMeasure.Occupied.charge_real
#print axioms XuGap.OriginalMeasure.Occupied.charge_fixed
#print axioms XuGap.OriginalMeasure.Occupied.spin_orientation
#print axioms XuGap.OriginalMeasure.Occupied.conjugate_field
#print axioms XuGap.OriginalMeasure.Occupied.conjugate_blade

end XuGap.OriginalMeasure.Occupied
