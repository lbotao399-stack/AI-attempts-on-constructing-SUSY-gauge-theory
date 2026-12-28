import XuGap.DifferenceKernel
import XuGap.OriginalDegree

/-!
# The two projections of the original finite overlap

Use the literal sign and grading. The projections may fail to commute.
Their difference is the Hermitian overlap times the original sign
convention for chirality.
-/

noncomputable section
open Matrix Module
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I]

def signPlane (G : CBlock I) : CBlock I := (1/2 : ℝ) • (1+G)

theorem signPlane_star {G : CBlock I} (h : star G = G) :
    (signPlane G)ᴴ = signPlane G := by
  change star (signPlane G) = _
  rw [signPlane,star_smul,star_add,star_one,h,star_trivial]

theorem signPlane_square {G : CBlock I} (h : G * G = 1) :
    signPlane G * signPlane G = signPlane G := by
  rw [signPlane,Matrix.smul_mul,Matrix.mul_smul,add_mul,one_mul,mul_add,mul_one,h]
  module

theorem signPlane_apply (G : CBlock I) (v : I → ℂ) :
    signPlane G *ᵥ v = (1/2 : ℝ) • (v + G *ᵥ v) := by
  have he : signPlane G *ᵥ v = (1/2 : ℝ) • ((1 + G) *ᵥ v) := by
    funext i
    exact smul_dotProduct (1/2 : ℝ) ((1 + G) i) v
  rw [he,add_mulVec,one_mulVec]

theorem signPlane_positive (G : CBlock I) (v : I → ℂ) :
    signPlane G *ᵥ v = v ↔ G *ᵥ v = v := by
  rw [signPlane_apply]
  constructor
  · intro h
    have he := congrArg (fun w : I → ℂ => (2 : ℝ) • w) h
    dsimp only at he
    rw [smul_smul,show (2:ℝ) * (1/2) = 1 by norm_num,one_smul,two_smul] at he
    exact add_left_cancel he
  intro h
  rw [h]
  module

theorem signPlane_negative (G : CBlock I) (v : I → ℂ) :
    signPlane G *ᵥ v = 0 ↔ G *ᵥ v = -v := by
  rw [signPlane_apply,smul_eq_zero,
    or_iff_right (by norm_num : (1/2 : ℝ) ≠ 0),add_comm,eq_neg_iff_add_eq_zero]

theorem original_chir_square (n : ℕ) [NeZero n] :
    (chir (n := n)) * chir = 1 := by
  rw [tupleSpin_chir,← map_mul,spinGrade_square,map_one]

theorem original_chir_star (n : ℕ) [NeZero n] :
    star (chir (n := n)) = chir := by
  rw [tupleSpin_chir,← tupleOp_star,spinGrade_star]

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem original_sign_square (h : originalActive r U) :
    polarity (wilsonH U) * polarity (wilsonH U) = 1 := by
  obtain ⟨V,rfl⟩ := (tupleConfig_bijective r.geometry.n).2 U
  rw [supported_polarity _ (β := r.beta) h,tupleConfig_polar,← map_mul]
  unfold originalActive at h
  rw [tupleConfig_density] at h
  rw [polarSign_square (physicalFrame V).kernel_hermitian (physical_kernel_gap (gaugeRegion_mem h)),
    map_one]

theorem original_sign_star (h : originalActive r U) :
    star (polarity (wilsonH U)) = polarity (wilsonH U) := by
  rw [supported_polarity _ (β := r.beta) h,polarSign_star]

def originalPlanes (h : originalActive r U) : ProjectionPair r.slots where
  P := signPlane chir
  Q := signPlane (-polarity (wilsonH U))
  starP := signPlane_star (original_chir_star _)
  starQ := signPlane_star (by rw [star_neg,original_sign_star h])
  sqP := signPlane_square (original_chir_square _)
  sqQ := signPlane_square (by rw [neg_mul_neg,original_sign_square h])

theorem originalPlanes_difference (h : originalActive r U) :
    (originalPlanes h).P - (originalPlanes h).Q = chir * r.actualD U := by
  rw [fixed_massless_literal,overlap,
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,Complex.coe_smul,Matrix.mul_smul,
    Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,original_chir_square,one_mul]
  change signPlane chir - signPlane (-polarity (wilsonH U)) = _
  unfold signPlane
  module

end XuGap

#print axioms XuGap.signPlane_star
#print axioms XuGap.signPlane_square
#print axioms XuGap.signPlane_apply
#print axioms XuGap.signPlane_positive
#print axioms XuGap.signPlane_negative
#print axioms XuGap.original_chir_square
#print axioms XuGap.original_chir_star
#print axioms XuGap.original_sign_square
#print axioms XuGap.original_sign_star
#print axioms XuGap.originalPlanes_difference
