import FrameRotations.Window

/-! The calibrated original variations converge on every cofinal sequence of moving inputs. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {C : Coordinates T} {F : Frame freeM T}

def transfer (C : Coordinates T) {α : Fin 2} {N : ℕ} (a : Range T α N) (i : ℕ) :
    freeM.X N →ₗ[ℂ] freeM.X (N+1) :=
  (C.J (N+1) i).toLinearMap ∘ₗ
    (factor C i • ((T.δb α).restrict a)) ∘ₗ (C.J N i).symm.toLinearMap

theorem Component.columns {α : Fin 2} (h : Component C α) (N : ℕ) :
    Columns (transfer C (h.range N)) (freeM.δb N α) := by
  intro j
  obtain ⟨y,e,t⟩ := h N j
  apply t.congr'
  filter_upwards [e] with i hi
  exact congrArg (C.J (N+1) i) (Subtype.ext hi)

theorem Component.move {α : Fin 2} (h : Component C α)
    (N : ℕ) (σ : ℕ → ℕ) (v : ℕ → T.L) (x : freeM.X N)
    (d : Tendsto σ atTop atTop) (u : (measured C).To N σ v x) :
    (measured C).To (N+1) σ (fun i => factor C (σ i) • T.δb α (v i))
      (freeM.δb N α x) := by
  obtain ⟨w,e,t⟩ := u
  let y (i : ℕ) := factor C (σ i) • ((T.δb α).restrict (h.range N)) (w i)
  refine ⟨y,fun i => congrArg (fun v => factor C (σ i) • T.δb α v) (e i),?_⟩
  change Tendsto (fun i => C.J N (σ i) (w i)) atTop (𝓝 x) at t
  have p := FrameRotations.columns (h.columns N) d t
  simpa only [transfer,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,LinearMap.smul_apply] using p

theorem Window.free (h : Window C) {l : LabelRotations T} (r : Rotations l (measured C)) :
    (measured C).Free3 :=
  ⟨factor_ne C,limit_of_two r,fun α => (h α).move,same_of_two r⟩

end FrameRotations

#print axioms FrameRotations.Component.columns
#print axioms FrameRotations.Component.move
#print axioms FrameRotations.Window.free
