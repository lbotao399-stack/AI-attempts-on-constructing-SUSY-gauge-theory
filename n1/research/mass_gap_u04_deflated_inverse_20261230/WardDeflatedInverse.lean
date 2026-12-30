import XuGap.WardDeflatedAttain
import XuGap.WardDefectExtract

/-!
# The inverse normal square has exactly the weights missing from the vacuum
-/

noncomputable section
open XuGap.ActualU1PolaritySpectralU01
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def resolvent (b : ℝ) := ((b^2:ℝ):ℂ) • (Aᴴ * A)⁻¹

def scaled (b : ℝ) (i : I) := b^2 * (levels A i)⁻¹

def slots (b : ℝ) (i : I) := scaled A b i ^ 2

theorem slots_nn (b : ℝ) (i : I) : 0 ≤ slots A b i := sq_nonneg _

theorem vacuum_power :
    pressure A 2 0 ^ 8 = ∏ i, levels A i ^ 2 := by
  rw [show 8 = 4*2 by decide,pressure_pow A (by decide)]
  simp only [band,zero_pow (by decide : 2*2 ≠ 0),add_zero]

variable [Nonempty I]

theorem normal_left (ha : ∀ i, 0 < levels A i) :
    partialSolve A * (Aᴴ * A) = 1 := by
  have hs : excluded A = 0 := by
    funext i
    simp [excluded,(ha i).ne']
  rw [partial_right,nullSpace,hs]
  simp [spec]

theorem as_spectral (b : ℝ) (ha : ∀ i, 0 < levels A i) :
    resolvent A b = spec (frame A) (scaled A b) := by
  rw [resolvent,Matrix.inv_eq_left_inv (normal_left _ ha),partialSolve,← spec_smul]
  rfl

theorem inverse_cost (b : ℝ) (ha : ∀ i, 0 < levels A i) (k : ℕ) :
    rankCost (resolvent A b) k = residual (slots A b) k := by
  rw [as_spectral _ _ ha,exact_rankCost]
  rfl

#print axioms XuGap.WardDeflated.resolvent
#print axioms XuGap.WardDeflated.scaled
#print axioms XuGap.WardDeflated.slots
#print axioms XuGap.WardDeflated.slots_nn
#print axioms XuGap.WardDeflated.vacuum_power
#print axioms XuGap.WardDeflated.normal_left
#print axioms XuGap.WardDeflated.as_spectral
#print axioms XuGap.WardDeflated.inverse_cost

end XuGap.WardDeflated
