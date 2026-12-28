import XuGap.DonorMove

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The one-particle metric, linear in the first row

Vectors in a creation column are encoded as rows. The Fock form
itself is antilinear on the left.
-/

variable {I : Type} [Fintype I]

def rowMetric (x y : Test I) := x ⬝ᵥ conjugated y

theorem rowMetric_sub (x y z : Test I) :
    rowMetric (x-y) z = rowMetric x z - rowMetric y z := sub_dotProduct x y _

theorem rowMetric_smul (c : ℂ) (x y : Test I) :
    rowMetric (c • x) y = c * rowMetric x y := smul_dotProduct c x _

theorem rowMetric_flip (x y : Test I) : conj (rowMetric x y) = rowMetric y x := by
  rw [rowMetric,RingHom.map_dotProduct]
  change conjugated x ⬝ᵥ conjugated (conjugated y) = _
  rw [conjugated_twice,dotProduct_comm]
  rfl

theorem rowMetric_swap {x y : Test I} (h : rowMetric x y = 0) : rowMetric y x = 0 := by
  rw [← rowMetric_flip,h,map_zero]

theorem rowMetric_sq (x : Test I) :
    rowMetric x x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum,rowMetric,dotProduct]
  exact sum_congr rfl fun i _ => Complex.mul_conj _

theorem rowMetric_scale (c : ℝ) (x : Test I) :
    rowMetric ((c:ℂ) • x) ((c:ℂ) • x) = (c:ℂ)^2 * rowMetric x x := by
  rw [rowMetric_smul,← rowMetric_flip _ x,rowMetric_smul,map_mul,Complex.conj_ofReal,
    rowMetric_flip x x,pow_two,mul_assoc]

theorem unit_scale {x : Test I} (h : x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ rowMetric (c • x) (c • x) = 1 := by
  have p : 0 < ∑ i, Complex.normSq (x i) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i,mem_univ _,lt_of_le_of_ne (Complex.normSq_nonneg _)
        (Ne.symm (mt Complex.normSq_eq_zero.mp hi))⟩
  let r := ∑ i, Complex.normSq (x i)
  refine ⟨((Real.sqrt r)⁻¹ : ℝ),Complex.ofReal_ne_zero.mpr (inv_ne_zero
    (Real.sqrt_pos.mpr p).ne'),?_⟩
  rw [rowMetric_scale,rowMetric_sq,← Complex.ofReal_pow,← Complex.ofReal_mul,inv_pow,
    Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne',Complex.ofReal_one]

#print axioms XuGap.OriginalMeasure.Occupied.rowMetric_sub
#print axioms XuGap.OriginalMeasure.Occupied.rowMetric_smul
#print axioms XuGap.OriginalMeasure.Occupied.rowMetric_flip
#print axioms XuGap.OriginalMeasure.Occupied.rowMetric_swap
#print axioms XuGap.OriginalMeasure.Occupied.rowMetric_sq
#print axioms XuGap.OriginalMeasure.Occupied.rowMetric_scale
#print axioms XuGap.OriginalMeasure.Occupied.unit_scale

end XuGap.OriginalMeasure.Occupied
