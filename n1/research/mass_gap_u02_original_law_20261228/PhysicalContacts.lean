import XuGap.EquationSupport
import XuGap.TuplePartition

/-!
# Undivided physical equation contacts on the original support

The expectation uses the fixed pre-source partition function.
Off support the full weighted identity vanishes on both sides.
-/

noncomputable section
open Matrix MeasureTheory Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} (r : ActualU1FiniteRegulator)

def originalProduct (U : r.gaugeConfig) (B : Matrix (Fin k) r.slots ℂ) : ℂ :=
  (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) * fieldWord U masslessTuning k B

theorem originalProduct_integrable (B : Matrix (Fin k) r.slots ℂ) :
    Integrable (fun U => originalProduct r U B) (linkMeasure r.geometry.n) :=
  actualU1_numerator_integrable r ⟨k,fun _ => B⟩ continuous_const

theorem originalProduct_contact (U : r.gaugeConfig) (B : Matrix (Fin k) r.slots ℂ)
    (u f : r.slots → ℂ) :
    originalProduct r U (appendedRows B u (r.physicalEquationRow U f)) =
      originalProduct r U B * (u ⬝ᵥ equationVector r.spacing f) -
        ∑ j, (B *ᵥ equationVector r.spacing f) j * originalProduct r U (B.updateRow j u) := by
  by_cases h : ActualFiniteSU2OverlapU01.gaugeDensity r.beta U = 0
  · simp [originalProduct,h]
  simp only [originalProduct,FixedRegulator.physicalEquationRow,equation_contact U h,
    mul_sub,Finset.mul_sum,mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm]

theorem actualU1_separated_zero (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)
    (u f : r.gaugeConfig → r.slots → ℂ)
    (hu : ∀ U, separatedSlots (u U) (f U))
    (hb : ∀ U j, separatedSlots (B U j) (f U)) :
    r.originalExpectation (k+2)
      (fun U => appendedRows (B U) (u U) (r.physicalEquationRow U (f U))) = 0 := by
  have he (U : r.gaugeConfig) :
      originalProduct r U (appendedRows (B U) (u U) (r.physicalEquationRow U (f U))) = 0 := by
    by_cases h : ActualFiniteSU2OverlapU01.gaugeDensity r.beta U = 0
    · simp [originalProduct,h]
    rw [originalProduct,FixedRegulator.physicalEquationRow,equation_separated _ h _ _ _ _ _
      (hu U) (hb U),mul_zero]
  change (∫ U, originalProduct r U (appendedRows (B U) (u U)
      (r.physicalEquationRow U (f U))) ∂linkMeasure r.geometry.n) / r.originalDenominator = 0
  simp only [he,integral_zero,zero_div]

theorem actualU1_source_perm (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)
    (π : Perm (Fin k)) :
    r.originalExpectation k (fun U => (B U).submatrix π id) =
      permutationWeight π * r.originalExpectation k B := by
  have he (U : r.gaugeConfig) : originalProduct r U ((B U).submatrix π id) =
      permutationWeight π * originalProduct r U (B U) := by
    rw [originalProduct,originalProduct,fieldWord_slot,fieldWord_slot,
      slotWord_permutation _ (slotCount_pos _),mul_left_comm]
  change (∫ U, originalProduct r U ((B U).submatrix π id) ∂linkMeasure r.geometry.n) / _ = _
  simp only [he,integral_const_mul,mul_div_assoc]
  rfl

theorem actualU1_source_repeat (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)
    {i j : Fin k} (h : i ≠ j) (he : ∀ U, B U i = B U j) :
    r.originalExpectation k B = 0 := by
  have hz (U : r.gaugeConfig) : fieldWord U masslessTuning k (B U) = 0 := by
    rw [fieldWord_slot,slotWord_repeat _ (slotCount_pos _) _ _ h (he U)]
  simp only [FixedRegulator.originalExpectation,FixedRegulator.originalNumerator,numerator,hz,
    mul_zero,integral_zero,zero_div]

end XuGap

#print axioms XuGap.originalProduct_integrable
#print axioms XuGap.originalProduct_contact
#print axioms XuGap.actualU1_separated_zero
#print axioms XuGap.actualU1_source_perm
#print axioms XuGap.actualU1_source_repeat
