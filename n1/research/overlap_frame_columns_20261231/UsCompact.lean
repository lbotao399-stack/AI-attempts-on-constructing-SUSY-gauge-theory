import FixfRecover
import PlyLetters

/-!
# Unitary pairs span the joint grade actions of the labels and free model
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel
variable {T : Theory} {h : LabelRotations T} {N : ℕ} {F : Frame freeM T}

theorem pol_both [FiniteDimensional ℂ (T.dim N)] (h : LabelRotations T)
    (l : Module.Dual ℂ (ActionSpace T N)) : Pol fun g => l (together h N g) := by
  let f := LinearMap.inl ℂ (Module.End ℂ (T.dim N)) (Module.End ℂ (freeM.X N))
  let q := LinearMap.inr ℂ (Module.End ℂ (T.dim N)) (Module.End ℂ (freeM.X N))
  have e : (fun g => l (together h N g)) = fun g =>
      (l.comp f) (action h N g) + (l.comp q) (freeM.rot N g) := by
    funext g
    simp only [LinearMap.comp_apply,← map_add]
    simp [together,f,q]
  rw [e]
  exact (pol_map (fun g => action h N g) (action_regular h N) _).add
    (pol_map (freeM.rot N) (model_pol N) _)

theorem compact_span [FiniteDimensional ℂ (T.dim N)] (h : LabelRotations T) (g : GroupPair) :
    together h N g ∈ Submodule.span ℂ (Set.range (fun k : CompactPair => together h N k.val)) := by
  let S := Submodule.span ℂ (Set.range (fun k : CompactPair => together h N k.val))
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).mp ?_
  intro l a
  refine GoT.WardLib.UnitaryMean.dense WardProof.UnitaryDense (pol_both h l) (Pol.const 0) ?_ g
  intro u hu hu'
  exact (Submodule.mem_dualAnnihilator l).mp a _
    (Submodule.subset_span (Set.mem_range_self (f := fun k : CompactPair => together h N k.val)
      (⟨u,hu,hu'⟩ : CompactPair)))

#print axioms FrameRotation.pol_both
#print axioms FrameRotation.compact_span
end FrameRotation
