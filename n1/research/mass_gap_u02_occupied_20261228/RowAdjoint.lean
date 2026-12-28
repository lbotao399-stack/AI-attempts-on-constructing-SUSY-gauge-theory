import XuGap.SlotAdjoint

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Arbitrary complex tests and the antilinear-left convention
-/

variable {I : Type}

def conjugated (f : Test I) : Test I := fun i => conj (f i)

def against (F : Ket I) (T : Test I →ₗ[ℂ] Acting I) : Test I →ₗ[ℂ] Ket I where
  toFun f := F.comp (T f)
  map_add' f g := by rw [map_add,LinearMap.comp_add]
  map_smul' c f := by rw [map_smul,LinearMap.comp_smul,RingHom.id_apply]

theorem against_apply (F : Ket I) (T : Test I →ₗ[ℂ] Acting I) (f : Test I) :
    against F T f = F.comp (T f) := rfl

theorem conjugated_twice (f : Test I) : conjugated (conjugated f) = f := by
  funext i
  exact starRingEnd_self_apply (f i)

variable [DecidableEq I] [Fintype I]

theorem form_tests (F G : Ket I) (T : Test I →ₗ[ℂ] Acting I) (f : Test I)
    (l : List I) (a : Bra I) :
    formAt F (G.comp (T f)) l a =
      ∑ i, f i * formAt F (G.comp (T (unitRow i))) l a := by
  calc
    _ = pairingAt l a F (against G T (∑ i, f i • unitRow i)) := by rw [unit_expand]; rfl
    _ = _ := by
      simp only [map_sum,map_smul,smul_eq_mul,pairing_apply,against_apply]

theorem adjoint_row {l : List I} (h : AllSlots l) (f : Test I) (F G : Ket I) :
    formAt (F.comp (raw f)) G l 1 = formAt F (G.comp (remove (conjugated f))) l 1 := by
  rw [← form_conj,form_tests,form_tests F,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,form_conj,adjoint_slot h]
  rfl

theorem reverse_adjoint {l : List I} (h : AllSlots l) (f : Test I) (F G : Ket I) :
    formAt (F.comp (remove f)) G l 1 = formAt F (G.comp (raw (conjugated f))) l 1 := by
  rw [← form_conj _ F,adjoint_row h,conjugated_twice,form_conj]

#print axioms XuGap.OriginalMeasure.Occupied.against_apply
#print axioms XuGap.OriginalMeasure.Occupied.conjugated_twice
#print axioms XuGap.OriginalMeasure.Occupied.form_tests
#print axioms XuGap.OriginalMeasure.Occupied.adjoint_row
#print axioms XuGap.OriginalMeasure.Occupied.reverse_adjoint

end XuGap.OriginalMeasure.Occupied
