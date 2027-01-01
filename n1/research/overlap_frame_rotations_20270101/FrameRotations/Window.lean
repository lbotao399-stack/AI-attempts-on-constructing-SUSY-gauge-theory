import FrameRotations.Gauge

/-! Only sufficiently late columns are tested. One common index at each finite weight suffices to recover the exact range of the barred variation. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {F : Frame freeM T}

def Component (C : Coordinates T) (α : Fin 2) : Prop :=
  ∀ (N : ℕ) (j : Fin (Module.finrank ℂ (freeM.X N))),
    let x := Module.finBasis ℂ (freeM.X N) j
    ∃ y : ℕ → T.dim (N+1),
      (∀ᶠ i in atTop, (y i : T.L) = factor C i • T.δb α ((C.J N i).symm x : T.L)) ∧
      Tendsto (fun i => C.J (N+1) i (y i)) atTop (𝓝 (freeM.δb N α x))

def Window (C : Coordinates T) : Prop := ∀ α, Component C α

def Range (T : Theory) (α : Fin 2) (N : ℕ) : Prop :=
  ∀ v ∈ T.dim N, T.δb α v ∈ T.dim (N+1)

variable {C : Coordinates T}

theorem Component.range {α : Fin 2} (h : Component C α) (N : ℕ) : Range T α N := by
  let b := Module.finBasis ℂ (freeM.X N)
  have p : ∀ᶠ i in atTop, ∀ j,
      T.δb α ((C.J N i).symm (b j) : T.L) ∈ T.dim (N+1) := by
    apply eventually_all.mpr
    intro j
    obtain ⟨y,t,_⟩ := h N j
    filter_upwards [t] with i a
    have d := (y i).property
    rw [a] at d
    exact ((T.dim (N+1)).smul_mem_iff (factor_ne C i)).mp d
  obtain ⟨i,t⟩ := p.exists
  intro v hv
  let x := C.J N i ⟨v,hv⟩
  have id : v = ((C.J N i).symm x : T.L) :=
    congrArg Subtype.val ((C.J N i).symm_apply_apply ⟨v,hv⟩).symm
  rw [id,← b.sum_repr x]
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact Submodule.sum_mem _ (fun j _ => (T.dim _).smul_mem _ (t j))

end FrameRotations

#print axioms FrameRotations.Component.range
