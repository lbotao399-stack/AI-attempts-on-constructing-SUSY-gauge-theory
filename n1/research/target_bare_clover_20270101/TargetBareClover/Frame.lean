import TargetBareClover.Wave

/-! A fixed calibration of the 26 columns. The identity gives the literal four-face reference. All equivariant choices are represented after removing the null directions. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetBareTransport TargetLabelMotion

theorem erase (f : ColumnsMap) (h : descends f) : f.comp faces = f := by
  apply LinearMap.ext
  intro u
  have e := h (u - faces u) (faces_null u)
  rw [map_sub,sub_eq_zero] at e
  exact e.symm

theorem erase_reference : reference.comp faces = reference :=
  erase _ fun _ d => cancel d

def calibrated (m : Mixing) : ColumnsMap := (orbit m).comp reference

theorem calibrate_id : calibrated LinearMap.id = reference := by
  have e : allowed LinearMap.id := fun _ _ _ _ _ h => h
  rw [calibrated,orbit_fixed e,LinearMap.id_comp]

theorem calibrate_turn (m : Mixing) : Equivariant (calibrated m) :=
  (restriction (orbit_allowed m)).2

theorem calibrate_erase (m : Mixing) : (calibrated m).comp faces = calibrated m :=
  erase _ (restriction (orbit_allowed m)).1

theorem calibrate_all (f : ColumnsMap) (h : Equivariant f) :
    calibrated (extend (f.comp faces)) = f.comp faces := by
  have e : descends (f.comp faces) := by
    intro u hu
    rw [LinearMap.comp_apply,faces_zero hu,map_zero]
  have d : allowed (extend (f.comp faces)) := commutes _ e (projected h)
  rw [calibrated,orbit_fixed d]
  exact LinearMap.ext (extend_on _ e)

theorem calibrated_column (m : Mixing) (l : Field) :
    calibrated m (faces (unit l)) = orbit m (centered l) := by
  rw [← LinearMap.comp_apply,calibrate_erase,calibrated,LinearMap.comp_apply,
    unit,reference_single]

theorem probe_entry {n : ℕ+} (Z : Wave) (μ m : Mixing)
    (l : Field) (x : Lattice n) (U : GaugeField (n*2)) :
    TargetBareTransport.entry Z μ (unit l,-calibrated m (faces (unit l))) x U =
      (∑ k, Z l k • latticeField x U k) -
      bareField x U (μ (orbit m (centered l))) := by
  rw [TargetBareTransport.entry,calibrated_column]
  simp only [unit,site_evaluation,map_neg,sub_eq_add_neg]
  rw [Fintype.sum_eq_single l]
  · simp
  · intro k hk
    simp [hk]

end
end TargetBareClover

#print axioms TargetBareClover.erase
#print axioms TargetBareClover.erase_reference
#print axioms TargetBareClover.calibrated
#print axioms TargetBareClover.calibrate_id
#print axioms TargetBareClover.calibrate_turn
#print axioms TargetBareClover.calibrate_erase
#print axioms TargetBareClover.calibrate_all
#print axioms TargetBareClover.calibrated_column
#print axioms TargetBareClover.probe_entry
