import ActualAuthorGeneratedExteriorRead432
import ActualGeneratedFullVector432

/-! Concrete full generated native Wick/path roster written in the
literal author Grassmann carrier on the actual physical MID sites.
The numerical open/pair rows are still actual source inputs, not
an arbitrary supplied exterior vector. -/
noncomputable section
namespace Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851

theorem toSlots_fromSlots (N : ℕ+) :
    (toSlots N).comp (fromSlots N) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext i
  change (Finsupp.linearEquivFunOnFinite ℂ ℂ (Slot N)).symm
    (fun j => v (slotEquiv N ((slotEquiv N).symm j))) i = v i
  have h := congrFun ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Slot N)).apply_symm_apply
    (fun j => v (slotEquiv N ((slotEquiv N).symm j)))) i
  exact h.trans (by simp)

def authorUnmap (N : ℕ+) : OutExt N →ₐ[ℂ] Paper.Grassmann N :=
  ExteriorAlgebra.map (fromSlots N)

theorem authorMap_unmap (N : ℕ+) (v : OutExt N) :
    authorMap N (authorUnmap N v)=v := by
  have h : (authorMap N).comp (authorUnmap N)=AlgHom.id ℂ (OutExt N) := by
    unfold authorMap authorUnmap
    rw [ExteriorAlgebra.map_comp_map,toSlots_fromSlots,ExteriorAlgebra.map_id]
  exact DFunLike.congr_fun h v

variable {n : ℕ}
  {O : Fin n → Type} [∀ i,Fintype (O i)]
  {P : (i : Fin n) → Fin n → Type} [∀ i j,Fintype (P i j)]

/-- The actual generated roster now has a physical author output slot,
not a new abstract field carrier. -/
def authorGeneratedKet (N : ℕ+) (a : ∀ i,O i → ℂ)
    (c : ∀ i j,P i j → ℂ) (target : ∀ i,O i → Paper.Component N) (h : ℝ) :
    Paper.Grassmann N :=
  authorUnmap N (generatedActualVector a c (fun i o => slotEquiv N (target i o)) h)

/-- Entire generated path/Wick roster transferred to literal author
Grassmann coefficients; every actual canonical coefficient is the
existing original actual base read. -/
theorem authorGeneratedKet_coeff (N : ℕ+) (a : ∀ i,O i → ℂ)
    (c : ∀ i j,P i j → ℂ) (target : ∀ i,O i → Paper.Component N) (h : ℝ)
    (out : Finset (Slot N)) :
    actualOutputCoefficient out (authorMap N (authorGeneratedKet N a c target h)) =
      originalActualBaseRead a c (fun i o => slotEquiv N (target i o)) h out := by
  rw [authorGeneratedKet,authorMap_unmap,actualGeneratedFullVectorExact,
    originalActualBaseVector_coeff]

#print axioms authorMap_unmap
#print axioms authorGeneratedKet_coeff
end Paper.ActualAuthorGeneratedExteriorRead432
