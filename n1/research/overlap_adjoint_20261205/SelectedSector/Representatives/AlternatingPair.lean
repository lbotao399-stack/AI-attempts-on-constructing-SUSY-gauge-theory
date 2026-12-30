import SelectedSector.ReverseRaw
import MassLift.Six

/-! The canonical antisymmetric ordering at dimension three.
The free algebra keeps both orders until their half-difference is taken. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

open MassLift

def alternate : Raw →ₗ[ℂ] Raw := (1/2 : ℂ) • (LinearMap.id - reverseRaw)

theorem alternate_apply (P : Raw) :
    alternate P = (1/2:ℂ) • (P - reverseRaw P) := rfl

theorem reverseRaw_singlet (α β : Fin 4) :
    reverseRaw (singletRaw α β) = singletRaw β α := by
  simp [singletRaw,reverseRaw_word]

theorem alternate_pair (α β : Fin 4) :
    alternate (singletRaw α β) = (1/2:ℂ) • (singletRaw α β - singletRaw β α) := by
  rw [alternate_apply,reverseRaw_singlet]

theorem alternate_swap (α β : Fin 4) :
    alternate (singletRaw α β) = -alternate (singletRaw β α) := by
  rw [alternate_pair,alternate_pair,← smul_neg,neg_sub]

theorem alternate_plus : alternate LatticeGap.Xi.plusRaw = LatticeGap.Xi.plusRaw := by
  rw [plus_expression,map_smul,map_sub,alternate_swap 0 1,alternate_pair]
  module

theorem alternate_refl (μ : Fin 4) (P : Raw) :
    alternate (refl μ P) = refl μ (alternate P) := by
  rw [alternate_apply,alternate_apply,reverseRaw_refl,LinearMap.map_smulₛₗ,map_sub]
  simp [Complex.conj_ofNat]

theorem alternate_par (P : Raw) : alternate (par P) = par (alternate P) := by
  rw [alternate_apply,alternate_apply,reverseRaw_par,map_smul,map_sub]

theorem alternate_six {P : Raw} (hP : P ∈ polyDim 6) :
    alternate P ∈ polyDim 6 ∧ classicalZero.mkQ (alternate P) = classicalZero.mkQ P := by
  rw [invariant_pairs] at hP
  induction hP using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨α,β⟩,rfl⟩ := h
    rw [alternate_pair]
    refine ⟨Submodule.smul_mem _ _ (sub_mem (singletRaw_mem _ _) (singletRaw_mem _ _)),?_⟩
    rw [map_smul,map_sub,class_swap β α,sub_neg_eq_add,← two_smul ℂ,smul_smul]
    norm_num
  | zero => rw [map_zero]; exact ⟨zero_mem _,rfl⟩
  | add _ _ _ _ hi hj =>
    rw [map_add]
    exact ⟨add_mem hi.1 hj.1,by rw [map_add,hi.2,hj.2,map_add]⟩
  | smul c _ _ hi =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ c hi.1,by rw [map_smul,hi.2,map_smul]⟩

#print axioms XuGap.SelectedSector.alternate
#print axioms XuGap.SelectedSector.alternate_apply
#print axioms XuGap.SelectedSector.reverseRaw_singlet
#print axioms XuGap.SelectedSector.alternate_pair
#print axioms XuGap.SelectedSector.alternate_swap
#print axioms XuGap.SelectedSector.alternate_plus
#print axioms XuGap.SelectedSector.alternate_refl
#print axioms XuGap.SelectedSector.alternate_par
#print axioms XuGap.SelectedSector.alternate_six
end XuGap.SelectedSector
