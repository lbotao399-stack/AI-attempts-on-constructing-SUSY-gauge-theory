import TrmIso

/-!
# Polynomial rotations on a native grade and the frame limit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {T : Theory} {M : LatticeDag.RingSplit.Free} {N : ℕ} {F : Frame M T}

theorem action_regular (h : LabelRotations T) (N : ℕ) : Regular (action h N) := by
  intro x l
  obtain ⟨f,hf⟩ := l.exists_extend
  obtain ⟨p,e⟩ := h.rot_poly x.val f
  refine ⟨p,fun g => ?_⟩
  exact (DFunLike.congr_fun hf (action h N g x)).symm.trans (e g.1 g.2)

theorem native_joint (h : LabelRotations T) (f : RotLimit F) (N : ℕ) :
    Joint (fun i => inFrame (action h N) (F.J N i)) (M.rot N) := by
  intro g x y t
  let v := fun i => (F.J N i).symm (x i)
  have a : F.To N id (fun i => (v i : T.L)) y :=
    ⟨v,fun _ => rfl,by simpa only [v,id_eq,LinearEquiv.apply_symm_apply] using t⟩
  obtain ⟨z,e,b⟩ := f g N id _ _ tendsto_id a
  have q : z = fun i => action h N g (v i) :=
    funext fun i => Subtype.ext (e i)
  rw [q] at b
  exact b

theorem exact_rotations (h : LabelRotations T) (f : RotLimit F) : Equivalent M T := by
  intro N
  letI : FiniteDimensional ℂ (T.dim N) := Module.Finite.equiv (F.J N 0).symm
  obtain ⟨E,e⟩ := exact_transport (action_regular h N) (F.J N) (native_joint h f N)
  refine ⟨E,fun g V W w => ?_⟩
  rw [show W = action h N g V from Subtype.ext w]
  exact e g V

#print axioms FrameRotation.action_regular
#print axioms FrameRotation.native_joint
#print axioms FrameRotation.exact_rotations
end FrameRotation
