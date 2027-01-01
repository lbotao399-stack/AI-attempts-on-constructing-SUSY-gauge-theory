import XuGap.Intermediate

/-!
# Removing the approximate identity in the translation commutator

The field is continuous in norm after both energies are bounded. Uniform
control in the mollification parameter is then needed to sum over the
intermediate energy. The pointwise infinite sum is proved convergent here.
-/

noncomputable section

open MeasureTheory Filter Topology

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {C : ℕ → ℝ} {R M h : ℝ}

theorem half_sum (a : ℝ) : HasSum (fun j : ℕ => a * (1/2:ℝ)^j) (2*a) := by
  have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left a
  rwa [show a * (1 - 1/2)⁻¹ = 2 * a by ring] at h

end XuGap
