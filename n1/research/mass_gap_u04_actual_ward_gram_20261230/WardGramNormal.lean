import XuGap.WardGramMonotone
import XuGap.WardGramResolvent

/-!
# The normal matrix at interpolated physical mass
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem blend_gram (P Q : Matrix I I ℂ) (hp : star P * P = 1) (hq : star Q * Q = 1)
    (m : ℝ) :
    let M := (((1+m)/2:ℝ):ℂ) • P + (((1-m)/2:ℝ):ℂ) • Q
    Mᴴ * M = 1 - (((1-m^2)/4:ℝ):ℂ) • ((P-Q)ᴴ * (P-Q)) := by
  change Pᴴ * P = 1 at hp
  change Qᴴ * Q = 1 at hq
  dsimp only
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, sub_mul, mul_sub, hp, hq]
  push_cast
  module

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)

theorem normal_formula (hU : gaugeDensity β U ≠ 0) (m : ℝ) :
    (kernel U m)ᴴ * kernel U m =
      1 - (((1-m^2)/4:ℝ):ℂ) •
        ((first n - second U)ᴴ * (first n - second U)) := by
  rw [pencil]
  exact blend_gram _ _ (first_unit _) (second_unit β U hU) _

#print axioms XuGap.WardGram.blend_gram
#print axioms XuGap.WardGram.normal_formula

end XuGap.WardGram
