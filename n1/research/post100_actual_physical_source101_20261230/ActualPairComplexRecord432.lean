import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace ActualPairComplexRecord432

/-- Realify one complete actual complex coefficient and its complex
occupied read without replacing it by its absolute value. Only the
known coefficient norm is divided, never a physical amplitude. -/
def realRead (c z : ℂ) : ℝ :=
  if ‖c‖=0 then 0 else (c*z).re/‖c‖

theorem exact_real_term (c z : ℂ) :
    ‖c‖*realRead c z = (c*z).re := by
  unfold realRead
  by_cases h : ‖c‖=0
  · have hc : c=0 := norm_eq_zero.mp h
    simp [hc]
  · rw [if_neg h]
    field_simp

theorem real_read_bound (c z : ℂ) : |realRead c z|≤‖z‖ := by
  unfold realRead
  by_cases h : ‖c‖=0
  · simp [h]
  · have hp : 0<‖c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    rw [if_neg h,abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    calc
      _≤‖c*z‖:=Complex.abs_re_le_norm _
      _=‖z‖*‖c‖:=by rw [norm_mul,mul_comm]

/-- Exact finite signed sum is preserved, including any cancellation
of complete graph records.  The realified weights retain unchanged
absolute coefficient budget and each slot evaluation bound. -/
theorem realify_complete_records {J : Type*} [Fintype J]
    (c z : J→ℂ) (slots : J→ℕ) (A h : ℝ)
    (hz : ∀ j, ‖z j‖≤A*h^(slots j)) :
    ∃ (cr zr : J→ℝ),
      (∀ j, |cr j|=‖c j‖) ∧
      (∀ j, |zr j|≤A*h^(slots j)) ∧
      (∑ j,cr j*zr j)=(∑ j,c j*z j).re := by
  refine ⟨fun j=>‖c j‖, fun j=>realRead (c j) (z j),?_,?_,?_⟩
  · intro j
    exact abs_of_nonneg (norm_nonneg _)
  · intro j
    exact (real_read_bound _ _).trans (hz j)
  · simp only [exact_real_term,Complex.re_sum]

end ActualPairComplexRecord432
#print axioms ActualPairComplexRecord432.exact_real_term
#print axioms ActualPairComplexRecord432.real_read_bound
#print axioms ActualPairComplexRecord432.realify_complete_records

