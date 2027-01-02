import Su2Block.Gaussian

/-! The Wick expansion with negative parameter is exactly the normalized positive-exponent Gaussian, tested on every exterior polynomial. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

def empty (n : ℕ) : Bra (Slot n) →ₐ[ℂ] ℂ :=
  ExteriorAlgebra.lift ℂ ⟨0, by simp⟩

theorem empty_letter (u : Test (Slot n)) : empty n (gen u) = 0 :=
  ExteriorAlgebra.lift_ι_apply ℂ _ _ u

variable [NeZero n] {s : ℝ}

theorem gaussian_unwick (e : Even n) (hs : 0 < s) (p : Bra (Slot n)) :
    gaussian n s (wick n (s:ℂ)⁻¹ p) = (s:ℂ)^(6*n^4) * empty n p := by
  induction p using CliffordAlgebra.right_induction with
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_smul,gaussian_empty e hs,
      map_smul,map_one,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,mul_add]
  | mul_ι u a _ =>
    change gaussian n s (wick n (s:ℂ)⁻¹ (a * gen u)) = _ * empty n (a * gen u)
    rw [wick_right,map_add,map_smul,smul_eq_mul,gaussian_right hs,map_mul,empty_letter,
      mul_zero,mul_zero,neg_mul,neg_add_cancel]

theorem gaussian_wick (e : Even n) (hs : 0 < s) (p : Bra (Slot n)) :
    ((s:ℂ)⁻¹)^(6*n^4) * gaussian n s p = empty n (wick n (-(s:ℂ)⁻¹) p) := by
  have h := gaussian_unwick e hs (wick n (-(s:ℂ)⁻¹) p)
  have hw := wick_cancel (-(s:ℂ)⁻¹) p
  rw [neg_neg] at hw
  rw [hw] at h
  rw [h,← mul_assoc,← mul_pow,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'),
    one_pow,one_mul]

theorem gaussian_unit (e : Even n) (hs : 0 < s) :
    ((s:ℂ)⁻¹)^(6*n^4) * gaussian n s 1 = 1 := by
  rw [gaussian_wick e hs,wick_one,map_one]

theorem gaussian_pair (e : Even n) (hs : 0 < s) (u v : Test (Slot n)) :
    ((s:ℂ)⁻¹)^(6*n^4) * gaussian n s (gen u * gen v) =
      (s:ℂ)⁻¹ * contactForm n u v := by
  rw [gaussian_wick e hs,wick_pair,map_sub,map_mul,empty_letter,zero_mul,
    map_smul,map_one,smul_eq_mul,mul_one,neg_mul,sub_neg_eq_add,zero_add]

end XuGap.Su2Construction.Block
end
