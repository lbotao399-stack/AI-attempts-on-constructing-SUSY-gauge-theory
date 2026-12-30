import XuGap.SharpSeaRow
import XuGap.SharpLowEntries

/-!
# Measurability of the actual coordinates at both ends

No independence between the coefficients and the choice of row is used.
-/

noncomputable section
open LinearMap XuGap.Measured.Sea
open scoped Matrix
namespace XuGap.SharpLow

variable {I J Ω : Type} [Fintype I] [Fintype J] [DecidableEq I] [MeasurableSpace Ω]
    {A : Ω → EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J} {u : Ω → J → ℂ}

theorem pull_coordinate (T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J)
    (v : J → ℂ) (i : I) :
    pull T v i = v ⬝ᵥ coords (T (vec (Pi.single i 1))) := by
  rw [← pull_eval]
  change pull T v i = pull T v ⬝ᵥ Pi.single i 1
  rw [dotProduct_single,mul_one]

theorem Borel.pull_row (ha : Borel A) (hu : Measurable u) :
    Measurable (fun ω => pull (A ω) (u ω)) := by
  apply measurable_pi_lambda
  intro i
  simp only [pull_coordinate,dotProduct]
  apply Finset.measurable_sum
  intro j _
  let x := vec (Pi.single i (1:ℂ))
  have h : Continuous (fun P : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ J => P x j) := by
    fun_prop
  exact ((measurable_pi_apply j).comp hu).mul (h.measurable.comp ha)

#print axioms XuGap.SharpLow.pull_coordinate
#print axioms XuGap.SharpLow.Borel.pull_row

end XuGap.SharpLow
