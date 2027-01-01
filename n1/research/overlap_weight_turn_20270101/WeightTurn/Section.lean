import WeightTurn.Quotient

/-! An unrestricted linear section through finite gauge invariant polynomials. The choice uses the whole filtration at once. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

open LatticeDag.OneMap

def polynomials : Submodule ℂ Raw := ⨆ n, polyDim n

theorem finite_poly {P : Raw} (h : P ∈ polynomials) : ∃ n, P ∈ polyDim n :=
  (Submodule.mem_iSup_of_directed _ (show Monotone polyDim from fun _ _ h => OneMap.polyDim_mono h).directed_le).mp h

def forget : polynomials →ₗ[ℂ] Label :=
  (classicalZero.mkQ.comp polynomials.subtype).codRestrict labels fun P => by
    obtain ⟨n,h⟩ := finite_poly P.property
    exact Submodule.mem_iSup_of_mem n (show classicalZero.mkQ P.val ∈ labelsUpTo n from
      ⟨P.val,h,rfl⟩)

theorem onto : Surjective forget := by
  intro V
  obtain ⟨n,P,h,e⟩ := exists_dim V
  exact ⟨⟨P,Submodule.mem_iSup_of_mem n h⟩,Subtype.ext e⟩

def Section (J : Label →ₗ[ℂ] Raw) : Prop :=
  ∀ V, V.val = classicalZero.mkQ (J V) ∧ J V ∈ polynomials

theorem choose_section : ∃ J, Section J := by
  obtain ⟨j,e⟩ := LinearMap.exists_rightInverse_of_surjective forget
    (LinearMap.range_eq_top.mpr onto)
  refine ⟨polynomials.subtype.comp j,fun V => ⟨?_,(j V).property⟩⟩
  have h := LinearMap.congr_fun e V
  exact congrArg Subtype.val h.symm

end WeightTurn

#print axioms WeightTurn.finite_poly
#print axioms WeightTurn.onto
#print axioms WeightTurn.choose_section
