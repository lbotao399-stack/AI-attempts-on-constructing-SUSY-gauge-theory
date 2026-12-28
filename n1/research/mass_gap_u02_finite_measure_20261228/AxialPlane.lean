import XuGap.HermitianMass

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The Hermitian half-overlap and the symmetric axial generator
-/

variable {I : Type} [Fintype I] [DecidableEq I]

structure Axial (H Q : Matrix I I ℂ) : Prop where
  herm : star H = H
  anti : H * Q = -(Q * H)
  circle : H * H + Q * Q = 1

theorem Axial.neg {H Q : Matrix I I ℂ} (a : Axial H Q) : Axial H (-Q) := by
  refine ⟨a.herm,?_,?_⟩
  · rw [mul_neg,neg_mul,a.anti]
  · rw [neg_mul_neg,a.circle]

theorem from_reflections (G S : Matrix I I ℂ) (hg : star G = G) (hs : star S = S)
    (eg : G * G = 1) (es : S * S = 1) :
    Axial ((1/2:ℂ) • (G+S)) ((1/2:ℂ) • (G-S)) := by
  constructor
  · rw [star_smul,star_add,show star (1/2:ℂ) = 1/2 by norm_num,hg,hs]
  · simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_sub,sub_mul,mul_add,add_mul,
      eg,es]
    module
  · simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_sub,sub_mul,mul_add,add_mul,
      eg,es]
    module

variable {n : ℕ} [NeZero n] (U : Config n)

def hermD : Op n := chir * overlap U

def axialQ : Op n := chir * (1 - overlap U)

theorem hermD_formula : hermD U = (1/2:ℂ) • (chir + polarity (wilsonH U)) := by
  rw [hermD,overlap,Algebra.mul_smul_comm,mul_add,mul_one,← mul_assoc,chir_sq,one_mul]

theorem axialQ_formula : axialQ U = (1/2:ℂ) • (chir - polarity (wilsonH U)) := by
  rw [axialQ,mul_sub,mul_one,← hermD,hermD_formula]
  module

variable (β : ℝ) (ha : gaugeDensity β U ≠ 0)
include ha

theorem actual_axial : Axial (hermD U) (axialQ U) := by
  rw [hermD_formula,axialQ_formula]
  exact from_reflections _ _ chir_star (polarity_star β U ha) chir_sq (polarity_sq β U ha)

theorem axial_star : star (axialQ U) = axialQ U := by
  rw [axialQ_formula,star_smul,star_sub,show star (1/2:ℂ) = 1/2 by norm_num,
    chir_star,polarity_star β U ha]

theorem axial_fixed : (slotSwap n).fixed (axialQ U) := by
  rw [axialQ_formula]
  exact (slotSwap n).fixed_smul (by simp [map_ofNat])
    ((slotSwap n).fixed_sub (fixed_lift _ real_grading) (fixed_polarity β U ha))

#print axioms XuGap.OriginalMeasure.Axial.neg
#print axioms XuGap.OriginalMeasure.from_reflections
#print axioms XuGap.OriginalMeasure.hermD_formula
#print axioms XuGap.OriginalMeasure.axialQ_formula
#print axioms XuGap.OriginalMeasure.actual_axial
#print axioms XuGap.OriginalMeasure.axial_star
#print axioms XuGap.OriginalMeasure.axial_fixed

end XuGap.OriginalMeasure
