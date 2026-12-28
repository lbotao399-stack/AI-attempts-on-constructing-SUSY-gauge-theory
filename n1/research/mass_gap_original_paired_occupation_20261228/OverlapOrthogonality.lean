import XuGap.PairedFrame

/-!
# The two terms of an overlap column are orthogonal in the real metric

A strictly positive test on the centered field precludes a kernel
of D + Z(1-D), including when D itself has zero modes.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I]

def pairQuadratic (Z : CBlock I) (v : I → ℂ) : ℝ :=
  (star v ⬝ᵥ (Z *ᵥ v)).re

def realColumnSplit (D : CBlock I) : Prop :=
  (1-D)ᴴ * D + Dᴴ * (1-D) = 0

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem original_grade_star (h : originalActive r U) :
    (r.actualD U)ᴴ = chir * r.actualD U * chir := by
  obtain ⟨V,rfl⟩ := (tupleConfig_bijective r.geometry.n).2 U
  unfold originalActive at h
  rw [tupleConfig_density] at h
  have hg := congrArg (tupleOp r.geometry.n) (massiveOverlap_grade V masslessTuning)
  rw [map_mul,map_mul,tupleOp_star,← tupleSpin_chir,← tupleConfig_massive V h] at hg
  change star (r.actualD _) * chir = chir * r.actualD _ at hg
  rw [← hg,Matrix.mul_assoc,original_chir_square,mul_one]
  rfl

theorem original_realColumnSplit (h : originalActive r U) : realColumnSplit (r.actualD U) := by
  have hf := congrArg (fun M => chir * M) (original_ginsparg_wilson h)
  dsimp only at hf
  unfold realColumnSplit
  rw [conjTranspose_sub,conjTranspose_one,original_grade_star h]
  rw [mul_add,mul_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_sub,mul_one,sub_mul,original_chir_square] at hf
  exact hf

theorem realColumnSplit.re_zero {D : CBlock I} (h : realColumnSplit D) (x : I → ℂ) :
    (star ((1-D) *ᵥ x) ⬝ᵥ (D *ᵥ x)).re = 0 := by
  have he : star ((1-D) *ᵥ x) ⬝ᵥ (D *ᵥ x) + star (D *ᵥ x) ⬝ᵥ ((1-D) *ᵥ x) = 0 := by
    rw [Matrix.star_mulVec,Matrix.star_mulVec,← dotProduct_mulVec,← dotProduct_mulVec,
      mulVec_mulVec,mulVec_mulVec,← dotProduct_add,← add_mulVec,h,zero_mulVec,dotProduct_zero]
  rw [star_dotProduct (D *ᵥ x) ((1-D) *ᵥ x)] at he
  have he' := congrArg Complex.re he
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.zero_re] at he'
  linarith

theorem realColumnSplit.no_kernel {D Z : CBlock I} (h : realColumnSplit D)
    (hz : ∀ v, v ≠ 0 → 0 < pairQuadratic Z v) {x : I → ℂ}
    (he : D *ᵥ x + Z *ᵥ ((1-D) *ᵥ x) = 0) : x = 0 := by
  have hv : (1-D) *ᵥ x = 0 := by
    by_contra hn
    have hp := hz _ hn
    have hs := h.re_zero x
    rw [eq_neg_of_add_eq_zero_left he,dotProduct_neg,Complex.neg_re] at hs
    unfold pairQuadratic at hp
    linarith
  rw [hv,mulVec_zero,add_zero] at he
  rwa [sub_mulVec,one_mulVec,he,sub_zero] at hv

end XuGap

#print axioms XuGap.original_grade_star
#print axioms XuGap.original_realColumnSplit
#print axioms XuGap.realColumnSplit.re_zero
#print axioms XuGap.realColumnSplit.no_kernel
