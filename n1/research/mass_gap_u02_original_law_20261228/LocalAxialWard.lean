import XuGap.AxialSiteRotation

/-!
# The finite local Ward law, including both action and source contacts

The marked term is the exact first variation of the original-plus-auxiliary
quadratic form, with the positive Majorana exponent. The Jacobian density
is a local diagonal trace, with no second copy of the index.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)

def axialVariation (f : Site r.geometry.n → ℂ) : CBlock (r.slots ⊕ r.slots) :=
  let L := axialLocal r U f
  let A := jointForm (actualU1Form r U) (-charge)
  Lᵀ * A + A * L

def axialMarked (B : Matrix (Fin k) r.slots ℂ) (f : Site r.geometry.n → ℂ) : ℂ :=
  (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) *
    ((1/2:ℂ) * slotPair (jointOrder (slotOrder r.geometry.n))
      (jointForm (actualU1Form r U) (-charge)) (jointRows B B) (axialVariation r U f))

def axialContact (B : Matrix (Fin k) r.slots ℂ) (f : Site r.geometry.n → ℂ) (i : Fin k) : ℂ :=
  originalCorrected r U (B.updateRow i ((B * siteMultiplier f * (chir (n := r.geometry.n))) i))

theorem axialContact_off (B : Matrix (Fin k) r.slots ℂ) (f : Site r.geometry.n → ℂ)
    (i : Fin k) (hi : ∀ a, B i a ≠ 0 → f a.1 = 0) : axialContact r U B f i = 0 := by
  rw [axialContact,axialLocal_off r B f i hi]
  simpa only [zero_smul,zero_mul] using originalCorrected_eigen r U B i 0

theorem axialMarked_global (B : Matrix (Fin k) r.slots ℂ) :
    axialMarked r U B (fun _ => 1) = 0 := by
  by_cases h : originalActive r U
  · simp [axialMarked,axialVariation,axialLocal_global,jointAxial_symmetry h,slotPair]
  unfold originalActive at h
  simp [axialMarked,not_ne_iff.mp h]

theorem originalCorrected_local (B : Matrix (Fin k) r.slots ℂ) (f : Site r.geometry.n → ℂ) :
    (∑ i, axialContact r U B f i) + axialMarked r U B f =
      (∑ x, f x * axialDensity r U x) * originalCorrected r U B := by
  by_cases h : originalActive r U
  · have hn := slotCount_pos r.geometry.n
    have he := slotPair_ward (jointOrder (slotOrder r.geometry.n)) (by omega)
      (jointForm (actualU1Form r U) (-charge))
      (jointForm_skew (actualU1Form_skew r U h) (by rw [transpose_neg,original_charge_skew]))
      (jointRows B B) (axialLocal r U f)
    simp only [axialContact,originalCorrected,originalJoint,jointWord,axialMarked,axialVariation,
      ← Finset.mul_sum,← mul_add]
    rw [← axialLocal_trace,mul_left_comm (axialLocal r U f).trace,← he]
    apply congrArg (_ * ·)
    apply congrArg (· + _)
    rw [slotVariation]
    apply Finset.sum_congr rfl
    intro i _
    rw [axialLocal_action,jointRows_update (r := r)]
    rfl
  unfold originalActive at h
  simp [axialContact,axialMarked,originalCorrected,originalJoint,not_ne_iff.mp h]

end XuGap

#print axioms XuGap.axialContact_off
#print axioms XuGap.axialMarked_global
#print axioms XuGap.originalCorrected_local
