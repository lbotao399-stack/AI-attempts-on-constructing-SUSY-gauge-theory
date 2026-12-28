import XuGap.MinusDilation
import XuGap.MinusCompare
import XuGap.MinusFloor

/-!
# Relative lower bound for the original reduced Pfaffian

The exponent counts the minus slots. The comparison needs no
derivative of a kernel projection, and the reference may be singular.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D E K L : CBlock (FullSlot n)} {C r : ℝ}

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem minusGram_scale_det (D : CBlock (FullSlot n)) (hr : 0 ≤ r) :
    ‖(minusGram (r • D)).det‖ = (r^(6*n^4))^2 * ‖(minusGram D).det‖ := by
  rw [minusGram_scale,det_mul,det_mul,Matrix.star_eq_conjTranspose,det_conjTranspose,
    norm_mul,norm_mul,norm_star,minusScale_det,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hr]
  ring

theorem minusGram_relative (k : plusKernel E L) (h : chargedOverlap E)
    (hn : Even n) (hr : 0 ≤ r)
    (he : ∀ v, opB (spinGrade n) v = -v → r * ‖opB D v‖ ≤ ‖opB E v‖) :
    (r^(6*n^4))^2 * ‖(minusGram D).det‖ ≤ reducedPf E L ^ 2 := by
  have hs : (minusGram E).det ≠ 0 := by
    rw [h.minus_det,k.full_pencil h]
    exact k.regular h
  have hv := minusGram_le (D := r • D) hs (by
    intro v hv
    rw [← Complex.coe_smul,map_smul,ContinuousLinearMap.smul_apply,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg hr]
    exact he v hv)
  rwa [minusGram_scale_det D hr,k.minus_det h hn,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (k.reduced_pos h hn).le] at hv

theorem minusFloor.pf_floor (m : minusFloor D C) (k : plusKernel D K)
    (h : chargedOverlap D) (hn : Even n) (hc : 0 < C) :
    C⁻¹^(6*n^4) ≤ reducedPf D K := by
  have he := minusGram_relative (D := 1) k h hn (inv_nonneg.mpr hc.le) (by
    intro v hv
    rw [map_one,ContinuousLinearMap.one_apply, inv_mul_le_iff₀ hc]
    exact m.lower v hv)
  rw [minusGram_identity,det_one,norm_one,mul_one] at he
  exact le_of_sq_le_sq he (k.reduced_pos h hn).le

theorem plusKernel.relative_pf (k : plusKernel D K) (h : chargedOverlap D)
    (l : plusKernel E L) (g : chargedOverlap E) (hn : Even n) (hr : 0 ≤ r)
    (he : ∀ v, opB (spinGrade n) v = -v → r * ‖opB D v‖ ≤ ‖opB E v‖) :
    r^(6*n^4) * reducedPf D K ≤ reducedPf E L := by
  have hv := minusGram_relative l g hn hr he
  rw [k.minus_det h hn,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (k.reduced_pos h hn).le,← mul_pow] at hv
  exact le_of_sq_le_sq hv (l.reduced_pos g hn).le

end XuGap

#print axioms XuGap.minusGram_scale_det
#print axioms XuGap.minusGram_relative
#print axioms XuGap.minusFloor.pf_floor
#print axioms XuGap.plusKernel.relative_pf
