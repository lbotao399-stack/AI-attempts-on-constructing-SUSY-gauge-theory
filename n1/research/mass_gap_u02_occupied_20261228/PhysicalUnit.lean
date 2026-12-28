import XuGap.FockForm
import XuGap.PairEnergy

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Norm one for the original occupied ket at every admitted background

This uses the full sum over independent one-slot choices. The
original Pfaffian need not be positive or nonzero as an input.
-/

variable {n : ℕ} [NeZero n]

theorem packed_form (W : Ket (Slot n)) (r : ℕ) (hr : r+r ≤ slotCount n)
    (a : Bra (Slot n)) :
    formAt (chart n W) (chart n W) (pairedList n (r+r)) a =
      (fullSquares W (frameList n r) (twisted (auxiliary n) a) : ℂ) := by
  induction r generalizing a with
  | zero =>
    change formAt (chart n W) (chart n W) [] a = _
    rw [form_empty]
    rfl
  | succ r ih =>
    have s : r.succ + r.succ = r+r+2 := by omega
    have t : r+r+2 ≤ slotCount n := by omega
    rw [s,paired_two,form_perm _ _ List.perm_append_comm,frameList,
      full_coordinate W _ _ _ _ (row_pair _ ⟨r,rfl⟩ t)]
    simp only [List.cons_append,List.nil_append,formAt,ih (by omega),
      twisted_raw auxiliary_shear,full_phase,map_smul,Complex.ofReal_add]

theorem fock_energy (W : Ket (Slot n)) :
    fockForm W W = (fullSquares W (chargeBasis n) 1 : ℂ) := by
  have e := slot_even n
  rw [Nat.even_iff] at e
  have d : slotCount n / 2 + slotCount n / 2 = slotCount n := by omega
  have h := packed_form W (slotCount n / 2) d.le 1
  rw [d,twisted,LinearMap.comp_apply,auxiliary_shear.empty,tilt_empty] at h
  rw [fock_coefficients,physical_paired]
  exact h

theorem original_unit {U : Config n} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0) :
    fockForm (original U) (original U) = 1 := by
  rw [fock_energy,unit_frame e ha,Complex.ofReal_one]

theorem occupied_nonzero {U : Config n} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0) :
    original U ≠ 0 := by
  intro h
  have t := original_unit e ha
  rw [h,map_zero] at t
  exact zero_ne_one t

#print axioms XuGap.OriginalMeasure.Occupied.packed_form
#print axioms XuGap.OriginalMeasure.Occupied.fock_energy
#print axioms XuGap.OriginalMeasure.Occupied.original_unit
#print axioms XuGap.OriginalMeasure.Occupied.occupied_nonzero

end XuGap.OriginalMeasure.Occupied
