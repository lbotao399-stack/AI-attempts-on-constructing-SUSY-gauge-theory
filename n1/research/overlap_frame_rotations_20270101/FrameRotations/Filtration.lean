import FrameRotations.FreeAction

/-! The actual inclusions intertwine and admit equivariant left inverses. We first split the invariant image, then read its coordinates one level lower. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
open Recon.Free
namespace FrameRotations

theorem inc_step (N : ℕ) (x : freeM.X N) :
    inc (N+1) (freeM.inc N x) = inc N x :=
  inc_pr (low_mono (Nat.le_succ N) (inc_low x))

theorem inc_faithful (N : ℕ) : Injective (freeM.inc N) := by
  intro v w h
  apply Recon.Free.inc_inj
  rw [← inc_step N v,← inc_step N w,h]

theorem inc_equivariant (N : ℕ) (g : G) (x : freeM.X N) :
    freeM.rot (N+1) g (freeM.inc N x) = freeM.inc N (freeM.rot N g x) := by
  apply Recon.Free.inc_inj
  rw [inc_step]
  change inc (N+1) (rt (N+1) g (freeM.inc N x)) = inc N (rt N g x)
  rw [inc_rot grade colour',inc_rot grade colour',inc_step]

theorem retract (N : ℕ) :
    ∃ r : freeM.X (N+1) →ₗ[ℂ] freeM.X N, (∀ x, r (freeM.inc N x) = x) ∧
      ∀ g v, r (freeM.rot (N+1) g v) = freeM.rot N g (r v) := by
  let P := LinearMap.range (freeM.inc N)
  have stable : ∀ g, ∀ v ∈ P, natural (N+1) g v ∈ P := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨freeM.rot N g x,(inc_equivariant N g x).symm⟩
  have loc : Loc (natural (N+1)) := fun v =>
    ⟨⊤,inferInstance,fun _ _ _ => Submodule.mem_top,Submodule.mem_top⟩
  obtain ⟨p,h,e,d⟩ := exists_projection WardProof.UnitaryDense (ρ := natural (N+1))
    (free_pol (N+1)) loc P stable
  let a : freeM.X (N+1) →ₗ[ℂ] freeM.X N := pr N ∘ₗ inc (N+1)
  have id (x : freeM.X N) : a (freeM.inc N x) = x :=
    (congrArg (pr N) (inc_step N x)).trans (pr_inc x)
  let r : freeM.X (N+1) →ₗ[ℂ] freeM.X N := a ∘ₗ p
  have left (x : freeM.X N) : r (freeM.inc N x) = x :=
    (congrArg a (e _ (LinearMap.mem_range_self (freeM.inc N) x))).trans (id x)
  have back (x : freeM.X (N+1)) : freeM.inc N (r x) = p x := by
    obtain ⟨w,hw⟩ := h x
    exact (congrArg (freeM.inc N) ((congrArg a hw.symm).trans (id w))).trans hw
  refine ⟨r,left,fun g v => (inc_faithful N) ?_⟩
  exact (back _).trans ((d g v).trans
    ((congrArg (freeM.rot (N+1) g) (back v).symm).trans (inc_equivariant N g (r v))))

end FrameRotations

#print axioms FrameRotations.inc_step
#print axioms FrameRotations.inc_faithful
#print axioms FrameRotations.inc_equivariant
#print axioms FrameRotations.retract
