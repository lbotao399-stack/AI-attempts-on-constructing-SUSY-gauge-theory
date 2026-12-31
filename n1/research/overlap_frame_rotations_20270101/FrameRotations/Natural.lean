import FrameRotations.Spin
import FrameRotations.Labels

/-! The full superalgebra orbit and its actual free multiplet compression. The resulting unitary span concerns the pair of rotations on the same group element. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

theorem orbit (v : FreeModel.Alg) : RotPol fun g => rotA g v := by
  induction v using FreeModel.ind with
  | c r => simp only [AlgHom.commutes]; exact .const _
  | e u =>
    simp only [rotA,FreeModel.sub,lift_ev,LinearMap.comp_apply]
    exact (colour_pol u).linear ev
  | o u =>
    simp only [rotA,FreeModel.sub,lift_od,LinearMap.comp_apply]
    exact (colour_pol u).linear od
  | m _ _ a b => simp only [map_mul]; exact a.mul b
  | a _ _ a b => simp only [map_add]; exact a.add b

theorem free_pol (N : ℕ) (x : freeM.X N) (l : freeM.X N →ₗ[ℂ] ℂ) :
    Pol (fun g => l (freeM.rot N g x)) :=
  (orbit (inc N x)).scalar (l ∘ₗ pr N)

variable {T : Theory}

def pair (l : LabelRotations T) (N : ℕ) (g : G) :
    Module.End ℂ (T.dim N) × Module.End ℂ (freeM.X N) :=
  (action l N g, freeM.rot N g)

theorem joint_span (l : LabelRotations T) (N : ℕ) [FiniteDimensional ℂ (T.dim N)]
    (g : G) : pair l N g ∈ Submodule.span ℂ (Set.range fun k : K => pair l N k.1) := by
  refine compact_span _ (fun L => ?_) _
  let U := Module.End ℂ (T.dim N)
  let V := Module.End ℂ (freeM.X N)
  have e (z : G) : L (pair l N z) =
      L (LinearMap.inl ℂ U V (action l N z)) + L (LinearMap.inr ℂ U V (freeM.rot N z)) := by
    rw [← map_add]
    simp [pair]
  simp only [e]
  exact (pol_hom (polynomial l N) (L ∘ₗ LinearMap.inl ℂ U V)).add
    (pol_hom (free_pol N) (L ∘ₗ LinearMap.inr ℂ U V))

end FrameRotations

#print axioms FrameRotations.orbit
#print axioms FrameRotations.free_pol
#print axioms FrameRotations.joint_span
