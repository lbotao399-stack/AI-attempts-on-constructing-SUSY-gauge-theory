import XuGap.CrossedAction
import XuGap.CrossedRule

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The generator sends a centered test to its chirality on the other copy
-/

variable {I : Type} [Fintype I] {C : Matrix I I ℂ}

theorem cross_first (hc : Cᵀ = -C) (u v f : Test I) :
    bracket (cross C u v) (firstX C f) = (u ⬝ᵥ f) • secondX C v := by
  exact rule_left (firstX C u) (secondB v) (firstB u) (secondX C v) (firstX C f)
    (u ⬝ᵥ f) (xx_first C hc u f) (xb_mixed C f v) (bx_first C u f) (xx_mixed C f v)

theorem cross_second (hc : Cᵀ = -C) (u v f : Test I) :
    bracket (cross C u v) (secondX C f) = (v ⬝ᵥ f) • firstX C u := by
  exact rule_right (firstX C u) (secondB v) (firstB u) (secondX C v) (secondX C f)
    (v ⬝ᵥ f) (xx_mixed C u f) (bx_second C v f) (bx_mixed C u f) (xx_second C hc v f)

variable {n : ℕ}

theorem generator_first (f : Test (Slot n)) :
    bracket (generator n) (firstX charge f) = secondX charge (f ᵥ* chir) := by
  rw [generator,bracket_sum]
  simp only [cross_first charge_transpose,← map_smul,← map_sum]
  rw [← Matrix.mulVec_transpose,grading_transpose]
  exact congrArg (secondX charge) (unit_expand (chir *ᵥ f))

theorem generator_second (f : Test (Slot n)) :
    bracket (generator n) (secondX charge f) = firstX charge (f ᵥ* chir) := by
  rw [generator,bracket_sum,Matrix.vecMul_eq_sum,map_sum]
  simp only [cross_second charge_transpose,unitRow,single_dotProduct,one_mul,map_smul]

#print axioms XuGap.OriginalMeasure.Occupied.cross_first
#print axioms XuGap.OriginalMeasure.Occupied.cross_second
#print axioms XuGap.OriginalMeasure.Occupied.generator_first
#print axioms XuGap.OriginalMeasure.Occupied.generator_second

end XuGap.OriginalMeasure.Occupied
