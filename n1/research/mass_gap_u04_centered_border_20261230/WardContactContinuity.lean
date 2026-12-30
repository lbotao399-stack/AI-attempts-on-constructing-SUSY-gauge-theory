import XuGap.WardContactPhysical
import XuGap.CommonFieldsInput

/-!
# No kinetic inverse in the mass limit

For fixed arbitrary polynomials the literal draft functional is a
finite linear combination of continuous undivided words.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.OriginalMeasure XuGap.WardGram
namespace XuGap.WardContact

variable {n k : ℕ} [NeZero n] (U : Config n)

theorem berezin_continuous (P : LatticeGap.Obs n) :
    Continuous (fun m => LatticeGap.berezin U m P) := by
  simp only [LatticeGap.berezin,LinearMap.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum]
  apply continuous_finset_sum
  intro l _
  apply Continuous.const_smul
  apply orderedWord_continuous _ _ (kernel U) _ (continuous_kernel U)
  exact continuous_const

theorem continuous_factor : Continuous (contactFactor U) :=
  (continuous_const.add (continuous_const.mul (continuous_kernel U))).neg

theorem continuous_augmented (f : Fin k → Slot n → ℂ) :
    Continuous fun m => (augmented U m f).det := by
  apply Continuous.matrix_det
  apply continuous_matrix
  rintro (i|i) (j|j)
  · change Continuous fun a => kernel U a i j
    exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_kernel U))
  · exact continuous_const
  · change Continuous fun a => (Matrix.of (orderRows f) * contactFactor U a) i j
    simp only [Matrix.mul_apply]
    apply continuous_finset_sum
    intro b _
    exact continuous_const.mul ((continuous_apply j).comp ((continuous_apply b).comp
      (continuous_factor U)))
  · exact continuous_const

#print axioms XuGap.WardContact.berezin_continuous
#print axioms XuGap.WardContact.continuous_factor
#print axioms XuGap.WardContact.continuous_augmented

end XuGap.WardContact
