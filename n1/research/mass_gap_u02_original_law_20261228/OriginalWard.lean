import XuGap.MassBreaking
import XuGap.OrderedVariation
import XuGap.MixedContacts

/-!
# The Jacobian and the physical ordered source variation

This is the infinitesimal law. No exponentiation or index-class
congruence is needed. The index has the single Majorana coefficient.
-/

noncomputable section
open Matrix MeasureTheory
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem originalAxial_trace (h : originalActive r U) :
    (originalAxial r U).trace = (originalIndex r U : ℂ) := originalIndex_trace h

theorem originalAxial_ward (h : originalActive r U) (B : Matrix (Fin k) r.slots ℂ) :
    (∑ j, inSlot (slotOrder r.geometry.n) (slotCount_pos _) (actualU1Form r U) B j
      ((B * originalAxial r U) j)) =
    (originalIndex r U : ℂ) * fieldWord U masslessTuning k B := by
  rw [← originalAxial_trace h]
  exact slotVariation_preserved (slotOrder r.geometry.n) (slotCount_pos _)
    (actualU1Form r U) (actualU1Form_skew r U h) B (originalAxial r U) (originalAxial_symmetry h)

theorem originalProduct_axial (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) :
    (∑ j, originalProduct r U (B.updateRow j ((B * originalAxial r U) j))) =
      (originalIndex r U : ℂ) * originalProduct r U B := by
  by_cases h : originalActive r U
  · simp only [originalProduct,← Finset.mul_sum]
    rw [mul_left_comm (originalIndex r U : ℂ),← originalAxial_ward h]
    rfl
  unfold originalActive at h
  simp [originalProduct,not_ne_iff.mp h]

theorem originalAxial_mass_ward (h : originalActive r U) (B : Matrix (Fin k) r.slots ℂ)
    (m : ℝ) :
    let A := ActualFiniteSU2OverlapU01.majoranaMatrix U m
    let D := r.actualD U
    let o := slotOrder r.geometry.n
    slotVariation o A B (originalAxial r U) + (1/2:ℂ) *
      slotPair o A B ((2*(m:ℂ)) • (charge * (1-D) * chir * (1-D))) =
    (originalIndex r U : ℂ) * fieldWord U m k B := by
  dsimp only
  rw [← originalAxial_massive h,← originalAxial_trace h]
  exact slotPair_ward _ (slotCount_pos _) _ (supported_skew _ (β := r.beta) h _) _ _

end XuGap

#print axioms XuGap.originalAxial_trace
#print axioms XuGap.originalAxial_ward
#print axioms XuGap.originalProduct_axial
#print axioms XuGap.originalAxial_mass_ward
