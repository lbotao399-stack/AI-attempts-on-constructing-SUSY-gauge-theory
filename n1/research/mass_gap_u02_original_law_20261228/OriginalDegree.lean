import XuGap.SaturatingRows
import XuGap.PhysicalContacts

/-!
# The exact singular sectors of the original massless matrix

Count all complex Dirac zero modes. The count is the first degree
detected by physical coordinate rows at that configuration. The
witness can depend on the configuration.
-/

noncomputable section
open Matrix Module
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} (r : ActualU1FiniteRegulator)

def actualU1Form (U : r.gaugeConfig) : Op r.geometry.n :=
  ActualFiniteSU2OverlapU01.majoranaMatrix U masslessTuning

def actualU1Nullity (U : r.gaugeConfig) : ℕ :=
  finrank ℂ (LinearMap.ker (r.actualD U).mulVecLin)

def originalActive (U : r.gaugeConfig) : Prop :=
  ActualFiniteSU2OverlapU01.gaugeDensity r.beta U ≠ 0

theorem actualU1Form_kernel (U : r.gaugeConfig) :
    LinearMap.ker (actualU1Form r U).mulVecLin = LinearMap.ker (r.actualD U).mulVecLin := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply]
  change (charge * r.actualD U) *ᵥ v = 0 ↔ _
  rw [← mulVec_mulVec]
  constructor
  · intro h
    have he := congrArg (fun x => (charge (n := r.geometry.n))ᵀ *ᵥ x) h
    dsimp only at he
    rw [mulVec_mulVec _ _ charge,tuple_charge_orthogonal,one_mulVec,mulVec_zero] at he
    exact he
  intro h
  rw [h,mulVec_zero]

theorem actualU1Form_skew (U : r.gaugeConfig) (h : originalActive r U) :
    (actualU1Form r U)ᵀ = -actualU1Form r U :=
  supported_skew U (β := r.beta) h masslessTuning

theorem slotCount_even (n : ℕ) : Even (slotCount n) := by
  rw [slotCount_eq,Nat.even_iff]
  omega

theorem actualU1Nullity_bound (U : r.gaugeConfig) :
    actualU1Nullity r U ≤ slotCount r.geometry.n := by
  apply (nullity_bound (r.actualD U)).trans_eq
  exact (Fintype.card_congr (slotOrder _)).trans (Fintype.card_fin _)

theorem actualU1Nullity_even (U : r.gaugeConfig) (h : originalActive r U) :
    Even (actualU1Nullity r U) := by
  rw [actualU1Nullity,← actualU1Form_kernel]
  apply skew_nullity_even _ (actualU1Form_skew r U h)
  rw [Fintype.card_congr (slotOrder r.geometry.n),Fintype.card_fin]
  exact slotCount_even _

theorem originalProduct_nonzero_iff (U : r.gaugeConfig) (B : Matrix (Fin k) r.slots ℂ) :
    originalProduct r U B ≠ 0 ↔ originalActive r U ∧ fitsDegree r.geometry.n k ∧
      Function.Surjective B.mulVec ∧ regularOnRows (actualU1Form r U) B := by
  rw [originalProduct,mul_ne_zero_iff,Complex.ofReal_ne_zero,fieldWord_slot]
  apply and_congr_right
  intro h
  rw [← fits_slotCount]
  exact slotWord_nonzero_iff _ (slotCount_pos _) _ (actualU1Form_skew r U h) B

theorem originalProduct_minimal (U : r.gaugeConfig) (h : originalActive r U)
    (B : Matrix (Fin k) r.slots ℂ) (hk : actualU1Nullity r U = k) :
    originalProduct r U B ≠ 0 ↔ Function.Bijective (kernelRead (actualU1Form r U) B) := by
  unfold originalActive at h
  rw [originalProduct,mul_ne_zero_iff,Complex.ofReal_ne_zero,and_iff_right h,fieldWord_slot]
  apply slotWord_minimal _ (slotCount_pos _) (slotCount_even _) _ (actualU1Form_skew r U h)
  rw [actualU1Form_kernel]
  exact hk

theorem originalProduct_below (U : r.gaugeConfig) (B : Matrix (Fin k) r.slots ℂ)
    (hk : k < actualU1Nullity r U) : originalProduct r U B = 0 := by
  by_cases h : originalActive r U
  · rw [originalProduct,fieldWord_slot]
    apply mul_eq_zero_of_right
    apply slotWord_below_nullity _ (slotCount_pos _) _ (actualU1Form_skew r U h)
    rw [actualU1Form_kernel]
    exact hk
  unfold originalActive at h
  simp [originalProduct,not_ne_iff.mp h]

theorem originalProduct_detects (U : r.gaugeConfig) (h : originalActive r U)
    (hk : actualU1Nullity r U = k) :
    ∃ s : Fin k → r.slots, Function.Injective s ∧
    originalProduct r U (Matrix.of fun j => r.physicalFieldRow (Pi.single (s j) 1)) ≠ 0 := by
  have ha : ((r.spacing^2 * Real.sqrt r.spacing : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have := r.spacing_pos
    positivity
  have he : finrank ℂ (LinearMap.ker (actualU1Form r U).mulVecLin) = k := by
    rw [actualU1Form_kernel]
    exact hk
  obtain ⟨s,hs,hm⟩ := slotWord_scaled_witness (slotOrder _) (slotCount_pos _) (slotCount_even _)
    _ (actualU1Form_skew r U h) he ha
  exact ⟨s,hs,mul_ne_zero (Complex.ofReal_ne_zero.mpr h) hm⟩

end XuGap

#print axioms XuGap.actualU1Form_kernel
#print axioms XuGap.actualU1Form_skew
#print axioms XuGap.slotCount_even
#print axioms XuGap.actualU1Nullity_bound
#print axioms XuGap.actualU1Nullity_even
#print axioms XuGap.originalProduct_nonzero_iff
#print axioms XuGap.originalProduct_minimal
#print axioms XuGap.originalProduct_below
#print axioms XuGap.originalProduct_detects
