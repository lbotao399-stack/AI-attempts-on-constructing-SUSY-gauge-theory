import TargetBareDifferences.Paint

/-! The split sum, with no analytic completion and no assumption on a mixing map. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open Classical

theorem images_finite (F : Path → End) (v : Bare) :
    Function.HasFiniteSupport (fun w => F w (part w v)) := by
  apply (part_finite v).subset
  intro w h hw
  apply h
  change F w (part w v) = 0
  rw [show part w v = 0 from hw, map_zero]

def assemble (F : Path → End) : End where
  toFun v := ∑ᶠ w, F w (part w v)
  map_add' u v := by
    simp only [map_add]
    exact finsum_add_distrib (images_finite F u) (images_finite F v)
  map_smul' r v := by
    simp only [map_smul, RingHom.id_apply, smul_finsum]

theorem assemble_eval (F : Path → End) (v : Bare) :
    assemble F v = ∑ᶠ w, F w (part w v) := rfl

theorem component (F : Path → End) (w : Path) (v : Bare) :
    assemble F (writePath w v) = F w v := by
  rw [assemble_eval, finsum_eq_single _ w]
  · simp [unwind]
  · intro t h
    simp [unwind, h]

theorem postcompose (D : End) (F : Path → End) (v : Bare) :
    D (assemble F v) = assemble (fun w => D.comp (F w)) v := by
  rw [assemble_eval, map_finsum D (images_finite F v)]
  rfl

theorem through (F : Path → End) (a : Axis) (v : Bare) :
    assemble F (assemble (fun w => writePath (a :: w)) v) =
      assemble (fun w => F (a :: w)) v := by
  rw [postcompose, assemble_eval, assemble_eval]
  apply finsum_congr
  exact fun w => component F (a :: w) _

def projection : End := assemble writePath

theorem recover (v : Bare) (w : Path) : part w (projection v) = part w v := by
  rw [projection, postcompose, assemble_eval, finsum_eq_single _ w]
  · simp [unwind]
  · intro t h
    simp [unwind, Ne.symm h]

theorem projected (F : Path → End) (v : Bare) : assemble F (projection v) = assemble F v := by
  simp only [assemble_eval, recover]

theorem idempotent (v : Bare) : projection (projection v) = projection v :=
  projected _ _

end
end TargetBareDifferences

#print axioms TargetBareDifferences.images_finite
#print axioms TargetBareDifferences.assemble
#print axioms TargetBareDifferences.assemble_eval
#print axioms TargetBareDifferences.component
#print axioms TargetBareDifferences.postcompose
#print axioms TargetBareDifferences.through
#print axioms TargetBareDifferences.projection
#print axioms TargetBareDifferences.recover
#print axioms TargetBareDifferences.projected
#print axioms TargetBareDifferences.idempotent
