import XuGap.WardGramNormal

/-!
# The shift in the test uses an ordinary positive mass
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

def testMass (m t : ℝ) := Real.sqrt ((m^2+t^2) / (1+t^2))

theorem testMass_pos (m : ℝ) {t : ℝ} (ht : 0 < t) : 0 < testMass m t := by
  unfold testMass
  positivity

theorem testMass_eq (m t : ℝ) : (1+t^2) * (1 - testMass m t ^ 2) = 1 - m^2 := by
  rw [testMass,Real.sq_sqrt (by positivity),mul_sub,mul_one,
    mul_div_cancel₀ _ (by positivity : (1+t^2:ℝ) ≠ 0)]
  ring

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)

theorem testMass_normal (hU : gaugeDensity β U ≠ 0) (m t : ℝ) :
    smooth (kernel U m) 1 t =
      ((1+t^2:ℝ):ℂ) • ((kernel U (testMass m t))ᴴ * kernel U (testMass m t)) := by
  rw [smooth,pow_one,mul_one,normal_formula β U hU,normal_formula β U hU,
    smul_sub,smul_smul,← Complex.ofReal_mul,← mul_div_assoc,testMass_eq]
  push_cast
  module

#print axioms XuGap.WardGram.testMass
#print axioms XuGap.WardGram.testMass_pos
#print axioms XuGap.WardGram.testMass_eq
#print axioms XuGap.WardGram.testMass_normal

end XuGap.WardGram
