import TargetBareDifferences.Components
import TargetBareDifferences.Colours

/-! Write a single path while preserving the complete bare polynomial on the middle bonds. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open Classical

def paint (t : Point) (a : Axis) : Bare := by
  let e := flag t a
  refine ⟨fun U => algebraMap ℂ Gluinos (dye (U e)), ?_⟩
  simp only [dye, div_eq_mul_inv, map_mul, map_sub, map_add]
  exact Bare.mul_mem (Bare.sub_mem (Bare.algebraMap_mem 2)
    (Bare.add_mem (BareTurned.entry_mem e 0 0) (BareTurned.entry_mem e 1 1)))
    (Bare.algebraMap_mem _)

def writePath : Path → End
  | [] => plug wires_middle
  | a :: w => (LinearMap.mul ℂ Bare (paint (address (a :: w)) a)).comp (plug wires_middle)

def ink (w : Path) (U : Links) : ℂ :=
  match w with
  | [] => 1
  | a :: tail => dye (U (flag (address (a :: tail)) a))

theorem written (w : Path) (v : Bare) (U : Links) :
    (writePath w v).val U = ink w U • v.val (readMiddle U) := by
  cases w with
  | nil =>
    rw [ink, one_smul]
    exact plug_read wires_middle v U
  | cons a w =>
    rw [Algebra.smul_def]
    change _ * (plug wires_middle v).val U = _
    rw [plug_read]; rfl

theorem sampled_write (o : Option Point) (a : Axis) (w : Path) (v : Bare) :
    sample o (writePath (a :: w) v) =
      if o = some (address (a :: w)) then v else 0 := by
  apply Subtype.ext
  funext U
  rw [sample_eval, written, read_fill, ink, flag_read]
  split <;> simp [dye_one, dye_zero]

theorem untagged (o : Option Point) (v : Bare) :
    sample o (writePath [] v) = v := by
  apply Subtype.ext
  funext U
  rw [sample_eval, written, read_fill, ink, one_smul]

theorem unwind (w t : Path) (v : Bare) :
    part w (writePath t v) = if w = t then v else 0 := by
  cases w <;> cases t <;>
    simp [part, untagged, sampled_write, address_injective.eq_iff]

end
end TargetBareDifferences

#print axioms TargetBareDifferences.paint
#print axioms TargetBareDifferences.writePath
#print axioms TargetBareDifferences.ink
#print axioms TargetBareDifferences.written
#print axioms TargetBareDifferences.sampled_write
#print axioms TargetBareDifferences.untagged
#print axioms TargetBareDifferences.unwind
