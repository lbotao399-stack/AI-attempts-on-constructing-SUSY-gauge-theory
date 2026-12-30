import FixfAction

/-!
# Charge columns and a nonvanishing tail from one nonzero free variation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {T : Theory} {M : LatticeDag.RingSplit.Free} {N : ℕ} {F : Frame M T}

theorem tail_nonzero (f : FreeFacts M) (h : ChargeColumns F) : ∀ᶠ i in atTop, F.c i ≠ 0 := by
  obtain ⟨χ,hn,hl,hh⟩ := f.chi
  have live := f.live χ hn hl hh
  have a : ∃ j, M.δb 7 1 (basis (M.X 7) j) ≠ 0 := by
    by_contra! bad
    have e := congrArg (M.δb 7 1) ((basis (M.X 7)).sum_repr χ)
    simp only [map_sum,map_smul,bad,smul_zero,Finset.sum_const_zero] at e
    exact live e.symm
  obtain ⟨j,b⟩ := a
  obtain ⟨v,r,t⟩ := h 1 7 j
  filter_upwards [t.eventually (eventually_ne_nhds b)] with i hi
  intro z
  have e : v i = 0 := Subtype.ext (by simpa only [z,zero_smul] using r i)
  exact hi (by rw [e,map_zero])

def chargeEntry (F : Frame M T) (N : ℕ) (α : Fin 2) (i : ℕ) : M.X N →ₗ[ℂ] T.L :=
  (T.δb α).comp ((T.dim N).subtype.comp (F.J N i).symm.toLinearMap)

theorem scaled_mem (h : ChargeColumns F) (N : ℕ) (α : Fin 2) (i : ℕ) (x : M.X N) :
    F.c i • chargeEntry F N α i x ∈ T.dim (N+1) := by
  apply basis_mem (F.c i • chargeEntry F N α i) (T.dim (N+1)) _ x
  intro j
  obtain ⟨v,r,_⟩ := h α N j
  exact (congrArg (fun x => x ∈ T.dim (N+1)) (r i)).mp (v i).property

theorem raise_dim (f : FreeFacts M) (h : ChargeColumns F) (N : ℕ) (α : Fin 2) (x : T.dim N) :
    T.δb α x.val ∈ T.dim (N+1) := by
  obtain ⟨i,a⟩ := (tail_nonzero f h).exists
  have z := scaled_mem h N α i (F.J N i x)
  change F.c i • T.δb α ((F.J N i).symm (F.J N i x)).val ∈ _ at z
  rw [LinearEquiv.symm_apply_apply] at z
  simpa only [inv_smul_smul₀ a] using (T.dim (N+1)).smul_mem (F.c i)⁻¹ z

#print axioms FrameRotation.tail_nonzero
#print axioms FrameRotation.chargeEntry
#print axioms FrameRotation.scaled_mem
#print axioms FrameRotation.raise_dim
end FrameRotation
