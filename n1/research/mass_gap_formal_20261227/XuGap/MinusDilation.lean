import XuGap.MinusRankTrace
import XuGap.MinusGram

/-!
# Scaling a Gram matrix on exactly the minus slots
-/

noncomputable section
open Matrix Module
namespace XuGap

theorem det_projector_scale {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : V →ₗ[ℂ] V}
    (h : LinearMap.IsProj (LinearMap.range f) f) (r : ℂ) :
    LinearMap.det (LinearMap.id + (r-1) • f) = r^finrank ℂ (LinearMap.range f) := by
  let R := LinearMap.range f
  let K := LinearMap.ker f
  let e : (R × K) ≃ₗ[ℂ] V := R.prodEquivOfIsCompl K h.isCompl
  have he : f = e.conj (LinearMap.prodMap LinearMap.id 0) := h.eq_conj_prodMap
  have hi : (LinearMap.id : V →ₗ[ℂ] V) =
      e.conj (LinearMap.prodMap LinearMap.id LinearMap.id) := by
    ext x
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearMap.prodMap_apply]
    simp
  have ha : (LinearMap.prodMap LinearMap.id LinearMap.id : R × K →ₗ[ℂ] R × K) +
      (r-1) • LinearMap.prodMap LinearMap.id 0 =
      LinearMap.prodMap (r • LinearMap.id) LinearMap.id := by
    ext v <;> simp [sub_smul]
  conv_lhs => rw [hi, he, ← map_smul, ← map_add, ha, LinearEquiv.conj_apply]
  rw [LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id, mul_one, mul_one]

variable {n : ℕ} [NeZero n]

def minusScale (n : ℕ) [NeZero n] (r : ℝ) : CBlock (FullSlot n) :=
  1 + (r-1) • (ordinaryMinus n)

theorem minusScale_det (n : ℕ) [NeZero n] (r : ℝ) :
    (minusScale n r).det = (r:ℂ)^(6*n^4) := by
  rw [minusScale,← Complex.coe_smul, Complex.ofReal_sub, Complex.ofReal_one,
    ← LinearMap.det_toLin',map_add,Matrix.toLin'_one,map_smul,← ordinaryMinus_rank n]
  exact det_projector_scale (block_projection (ordinaryMinus_square n)) _

theorem minusScale_compress (n : ℕ) [NeZero n] (r : ℝ) :
    (ordinaryMinus n) * minusScale n r = r • (ordinaryMinus n) ∧ (1-(ordinaryMinus n)) * minusScale n r = 1-(ordinaryMinus n) := by
  constructor
  · rw [minusScale,mul_add,mul_one,Algebra.mul_smul_comm,ordinaryMinus_square]
    module
  · rw [sub_mul,one_mul,minusScale,mul_add,mul_one,Algebra.mul_smul_comm,ordinaryMinus_square]
    module

theorem minusGram_scale (D : CBlock (FullSlot n)) (r : ℝ) :
    minusGram (r • D) = star (minusScale n r) * minusGram D * minusScale n r := by
  obtain ⟨ha,hb⟩ := minusScale_compress n r
  have hc : star (minusScale n r) * (1-(ordinaryMinus n)) = 1-(ordinaryMinus n) := by
    simpa only [Matrix.star_mul,star_sub,star_one,minus_self] using congrArg star hb
  have he : r • D * (ordinaryMinus n) = D * (ordinaryMinus n) * minusScale n r := by
    rw [mul_assoc,ha,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]
  rw [minusGram,minusGram,he,Matrix.star_mul,mul_add,add_mul,hc,hb]
  simp only [mul_assoc]

end XuGap

#print axioms XuGap.det_projector_scale
#print axioms XuGap.minusScale_det
#print axioms XuGap.minusScale_compress
#print axioms XuGap.minusGram_scale
