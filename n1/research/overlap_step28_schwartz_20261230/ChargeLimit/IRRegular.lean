import ChargeLimit.IRGap

/-! No zeros of the rescaled denominator away from the true periodic origins. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Screening (gap g)

def Safe (r : ℝ) (u : Space) :=
  u ≠ 0 ∧ ∀ i, |r * u i| < 2 * Real.pi

lemma defect_pos (h : Safe r u) (hr : r ≠ 0) : 0 < defect (z r u) := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! he
    exact h.1 (by ext i; exact he i)
  have hv := abs_lt.mp (h.2 i)
  have hn := (Real.cos_eq_one_iff_of_lt_of_lt hv.1 hv.2).not.mpr (mul_ne_zero hr hi)
  rw [z,defect]
  apply Finset.sum_pos'
  · intro j _
    rw [Dispersion.real_phase]
    exact sub_nonneg.mpr (Real.cos_le_one _)
  refine ⟨i,Finset.mem_univ i,?_⟩
  rw [Dispersion.real_phase]
  exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hn)

lemma positive (h : Safe r u) : 0 < denom r u := by
  by_cases hr : r = 0
  · rw [hr,denom_zero]
    exact half_pos (pow_pos (norm_pos_iff.mpr h.1) _)
  have hp : 0 < gap (z r u) := by
    rw [gap,mass]
    linarith [(unitary r u).one_le,defect_pos h hr]
  rw [denom_eq] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg r)

def scaled (r : ℝ) (u : Space) : Spin :=
  r • (1:Spin) - (denom r u)⁻¹ • slash (oddPart r u)

lemma scaled_zero (u : Space) :
    scaled 0 u = -(2/‖u‖^2 : ℝ) • slash u.ofLp := by
  rw [scaled,denom_zero,odd_zero,zero_smul,zero_sub,inv_div,neg_smul]

lemma scaled_eq (hr : r ≠ 0) (u : Space) : scaled r u = r • g (z r u) := by
  rw [scaled,g,denom_eq,odd_eq,Dispersion.slash_scale,smul_sub,smul_smul,smul_smul]
  congr 2
  rw [mul_inv]
  field_simp

end ChargeLimit.Infrared
