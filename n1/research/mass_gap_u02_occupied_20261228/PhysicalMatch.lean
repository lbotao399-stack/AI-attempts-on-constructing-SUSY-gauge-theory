import XuGap.ContactMatch
import XuGap.DeletionSupport

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Exact contact matching on the original undivided words
-/

variable {n : ℕ}

def touched (f : Test (Slot n)) := f ᵥ* charge

theorem touch_slot (i j : Slot n) : touched (unitRow i) ⬝ᵥ unitRow j =
    if i.1 = j.1 ∧ i.2.2 = j.2.2 then chargeSpin i.2.1 j.2.1 else 0 := by
  rw [touched,unitRow,unitRow,Matrix.single_one_vecMul,dotProduct_single_one]
  rfl

theorem touch_same_chirality (u v : Line n)
    (h : touched u.row ⬝ᵥ v.row ≠ 0) : u.sign = v.sign := by
  have p : u.sign * (touched u.row ⬝ᵥ v.row) =
      v.sign * (touched u.row ⬝ᵥ v.row) := by
    rw [touched,← smul_eq_mul,← smul_dotProduct,← Matrix.vecMul_smul,← u.chiral,
      Matrix.vecMul_vecMul,charge_grading,← Matrix.vecMul_vecMul,← Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose,chir_transpose,v.chiral,dotProduct_smul,smul_eq_mul]
  exact mul_right_cancel₀ h p

variable [NeZero n]

theorem separated (U : Config n) (l : List (Test (Slot n)))
    (h : l.Pairwise (fun u v => touched u ⬝ᵥ v = 0)) :
    bareSource U (letters l) = centeredSource U (letters l) ∧
    centeredField U (letters l) = original U (letters l) := by
  constructor
  · rw [← contact_restore U,times,LinearMap.comp_apply,contact_shear.untouched _ h]
  · rw [centeredField,times,LinearMap.comp_apply,contact_shear.untouched _ h]

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem raw_witness (l : List (Test r.slots)) (h : bareSource U (letters l) ≠ 0) :
    ∃ s, Matches touched l s ∧ Surviving r U s ∧ centeredSource U (letters s) ≠ 0 := by
  rw [← contact_restore U] at h
  obtain ⟨s,p,t⟩ := contact_shear.witness _ _ h
  exact ⟨s,p,support_centered r U ha s t,t⟩

theorem center_witness (l : List (Test r.slots)) (h : centeredField U (letters l) ≠ 0) :
    ∃ s, Matches touched l s ∧ Surviving r U s ∧ original U (letters s) ≠ 0 := by
  obtain ⟨s,p,t⟩ := contact_shear.witness l (original U) h
  exact ⟨s,p,support_original r U ha s t,t⟩

#print axioms XuGap.OriginalMeasure.Occupied.touch_slot
#print axioms XuGap.OriginalMeasure.Occupied.touch_same_chirality
#print axioms XuGap.OriginalMeasure.Occupied.separated
#print axioms XuGap.OriginalMeasure.Occupied.raw_witness
#print axioms XuGap.OriginalMeasure.Occupied.center_witness

end XuGap.OriginalMeasure.Occupied
