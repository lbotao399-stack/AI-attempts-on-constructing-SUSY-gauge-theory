import FrameRotations.Canonical
import FrameRotations.Tests

/-! A normalized average on every level, retaining both the exact group law and the pointwise asymptotic identity. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {F : Frame freeM T} {l : LabelRotations T}

structure Level (F : Frame freeM T) (l : LabelRotations T) (N : ℕ) where
  A : ℕ → T.dim N →ₗ[ℂ] freeM.X N
  atNode : ∀ i v (f : freeM.X N →ₗ[ℂ] ℂ),
    f (A i v) = m (fun g => f (freeM.rot N g (F.J N i (action l N g⁻¹ v))))
  fixed : ∀ i g v, A i (action l N g v) = freeM.rot N g (A i v)
  invertible : ∀ᶠ i in atTop, Bijective (A i)
  tends : ∀ x, Tendsto (fun i => A i ((F.J N i).symm x)) atTop (𝓝 x)

theorem level (h : Rotations l F) (N : ℕ) : Nonempty (Level F l N) := by
  haveI : FiniteDimensional ℂ (T.dim N) :=
    FiniteDimensional.of_injective (F.J N 0).toLinearMap (F.J N 0).injective
  have v := moving l (limit_of_two h) N
  have p := polynomial l N
  obtain ⟨s,w,r⟩ := rule p
  obtain ⟨e,q⟩ := equivalent p v
  exact ⟨⟨fun i => blend (action l N) (freeM.rot N) s w (F.J N i).toLinearMap,
    fun i => normalized r e q _, fun i => intertwine p r v _,
    improves r v,converges r v⟩⟩

def levels (h : Rotations l F) (N : ℕ) : Level F l N :=
  Classical.choice (level h N)

end FrameRotations

#print axioms FrameRotations.level
