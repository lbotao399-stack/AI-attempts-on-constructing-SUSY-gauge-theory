import XuGap.WardSeaOrder
import XuGap.WindowWick
import XuGap.ExteriorEquation
import XuGap.SeaResolved

/-!
# The actual massive word and a single vacuum factor

The reading is the repository's undivided fieldKet on the same links.
Each supplied row may depend on the configuration. The inverse is only
used inside the admitted set at positive mass.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m)

def inverseRow (m : ℝ) (u : Test (Slot n)) := u ᵥ* ((massive U m)⁻¹ * -charge)

def uncut (m : ℝ) (u v : Test (Slot n)) := inverseRow U m u ⬝ᵥ v

theorem uncut_heights (H : Heights (square U)) (m : ℝ) (u v : Test (Slot n)) :
    uncut U m u v = ∑ x ∈ H.points, entry U H u v (massive U m)⁻¹ x :=
  (entry_total U H u v _).symm

include ha hm

theorem inverseRow_eq (u : Test (Slot n)) :
    inverseRow U m u ᵥ* majoranaMatrix U m = u := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (massive_unit β U m ha hm)
  rw [inverseRow,Matrix.vecMul_vecMul,majoranaMatrix,mul_assoc,← mul_assoc (-charge),
    charge_inverse,one_mul,Matrix.nonsing_inv_mul _ h,Matrix.vecMul_one]

theorem inverseRow_read (u : Test (Slot n)) (x : Bra (Slot n)) :
    fieldKet U m (raw u x) = fieldKet U m (remove (inverseRow U m u) x) := by
  have h := field_contract (m := m) ha (inverseRow U m u) x
  rwa [inverseRow_eq U ha hm] at h

theorem contractions :
    Contractions raw (fun u => remove (inverseRow U m u)) (uncut U m) (fieldKet U m) 1 where
  read := inverseRow_read U ha hm
  cross u v := remove_raw (inverseRow U m u) v
  stop u := remove_empty (inverseRow U m u)

theorem wick_original (k : ℕ) (f : Fin k → Test (Slot n)) :
    leftSourceCoefficient U m k f =
      vacuum U m * pairs (uncut U m) (List.ofFn f) := by
  rw [← original_order,(contractions U ha hm).full,field_empty]
  simp only [add_zero]

theorem wick_resolved (H : Heights (square U)) (k : ℕ) (f : Fin k → Test (Slot n)) :
    leftSourceCoefficient U m k f = vacuum U m *
      pairs (fun u v => ∑ x ∈ H.points, entry U H u v (massive U m)⁻¹ x) (List.ofFn f) := by
  have e : uncut U m = fun u v => ∑ x ∈ H.points, entry U H u v (massive U m)⁻¹ x :=
    funext fun u => funext fun v => uncut_heights U H m u v
  rw [wick_original U ha hm,e]

#print axioms XuGap.Measured.Sea.inverseRow
#print axioms XuGap.Measured.Sea.uncut
#print axioms XuGap.Measured.Sea.uncut_heights
#print axioms XuGap.Measured.Sea.inverseRow_eq
#print axioms XuGap.Measured.Sea.inverseRow_read
#print axioms XuGap.Measured.Sea.contractions
#print axioms XuGap.Measured.Sea.wick_original
#print axioms XuGap.Measured.Sea.wick_resolved

end XuGap.Measured.Sea
