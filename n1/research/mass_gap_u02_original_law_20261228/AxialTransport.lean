import XuGap.SourceExponential
import XuGap.JointContinuity
import XuGap.PairSubtraction

/-!
# The two exact axial laws at an arbitrary angle

For the raw coefficient rotate by Γ(1-D). After the contact correction
the same law holds with the onsite Γ, with the identical index factor.
The physical parameter is t = i α. The proof holds for all complex t.
-/

noncomputable section
open Matrix NormedSpace
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem originalAxial_jacobian (h : originalActive r U) (t : ℂ) :
    (exp ℂ (t • originalAxial r U)).det = Complex.exp (t * originalIndex r U) := by
  rw [slotWord_exponential_det (slotOrder r.geometry.n) (slotCount_pos _),originalAxial_trace h]

theorem originalAxial_berezin (h : originalActive r U) (t : ℂ) :
    (exp ℂ (t • originalAxial r U)).det⁻¹ = Complex.exp (-(t * originalIndex r U)) := by
  rw [originalAxial_jacobian h,Complex.exp_neg]

theorem originalProduct_flow (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) (t : ℂ) :
    originalProduct r U (flowingRows B (originalAxial r U) t) =
      Complex.exp (t * originalIndex r U) * originalProduct r U B := by
  by_cases h : originalActive r U
  · have he := slotWord_exponential (slotOrder r.geometry.n) (slotCount_pos _)
      (actualU1Form r U) (originalAxial r U) (actualU1Form_skew r U h) (originalAxial_symmetry h) B t
    rw [originalAxial_trace h] at he
    rw [originalProduct,originalProduct,mul_left_comm (Complex.exp _)]
    exact congrArg (_ * ·) he
  unfold originalActive at h
  simp [originalProduct,not_ne_iff.mp h]

theorem onsite_flow_derivative (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) (t : ℂ) (j : Fin k) (a : r.slots ⊕ r.slots) :
    let R := flowingRows B (chir (n := r.geometry.n))
    HasDerivAt (fun z => jointRows (R z) (R z) j a)
      ((jointRows (R t) (R t) * jointAxial r U) j a) t := by
  dsimp only
  rw [jointAxial_rows]
  cases a with
  | inl i => exact flowingRows_derivative B (chir (n := r.geometry.n)) _ j i
  | inr i => exact flowingRows_derivative B (chir (n := r.geometry.n)) _ j i

theorem originalCorrected_flow (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) (t : ℂ) :
    originalCorrected r U (flowingRows B (chir (n := r.geometry.n)) t) =
      Complex.exp (t * originalIndex r U) * originalCorrected r U B := by
  by_cases h : originalActive r U
  · have hn := slotCount_pos r.geometry.n
    have he := slotWord_flow (jointOrder (slotOrder r.geometry.n)) (by omega)
      (jointForm (actualU1Form r U) (-charge)) (jointAxial r U)
      (jointForm_skew (actualU1Form_skew r U h) (by rw [transpose_neg,original_charge_skew]))
      (jointAxial_symmetry h)
      (fun z => jointRows (flowingRows B (chir (n := r.geometry.n)) z)
        (flowingRows B (chir (n := r.geometry.n)) z)) (onsite_flow_derivative r U B) t
    rw [flowingRows_zero,jointAxial_trace h] at he
    simp only [originalCorrected,originalJoint,jointWord]
    rw [he,mul_left_comm]
  unfold originalActive at h
  simp [originalCorrected,originalJoint,not_ne_iff.mp h]

end XuGap

#print axioms XuGap.originalAxial_jacobian
#print axioms XuGap.originalAxial_berezin
#print axioms XuGap.originalProduct_flow
#print axioms XuGap.onsite_flow_derivative
#print axioms XuGap.originalCorrected_flow
