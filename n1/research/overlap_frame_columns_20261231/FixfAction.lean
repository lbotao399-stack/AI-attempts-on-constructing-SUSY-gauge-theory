import FixfBasis
import FixfRotation

/-!
# The fixed-column rotation tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {T : Theory} {M : LatticeDag.RingSplit.Free} {N : ℕ} {F : Frame M T}

theorem columns_of_rot (h : LabelRotations T) (a : RotLimit F) (N : ℕ) (g : GroupPair) :
    RotColumns h F N g :=
  fun _ => native_joint h a N g _ _ tendsto_const_nhds

theorem rot_of_columns (h : LabelRotations T) (a : ∀ N g, RotColumns h F N g) : RotLimit F := by
  intro g N σ w v t b
  obtain ⟨u,r,k⟩ := b
  refine ⟨fun i => action h N g (u i),fun i => ?_,?_⟩
  · change T.rot g (u i).val = T.rot g (w i)
    rw [r]
  · have z := basis_limit (A := fun i => inFrame (action h N) (F.J N i) g)
      (B := M.rot N g) (a N g) t k
    simpa only [apply_frame,LinearEquiv.symm_apply_apply] using z

#print axioms FrameRotation.columns_of_rot
#print axioms FrameRotation.rot_of_columns
end FrameRotation
