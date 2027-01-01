import ChargeLimit.FlatPressure.Excess

/-! Use the integer part of the smaller of the period and the cube root of beta. The branch L=N includes arbitrarily large couplings at fixed volume. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatPressure

open Bulk (count Estimates tilt charge barrier)
open FlatDet (above below tax reference vacuum)
open MassBound (partition marginal)
open Minor (fermionic bosonic)
variable {N L : ℕ+} {β r m x y u d a b s K : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def root (β : ℝ) := β ^ (1/3:ℝ)

lemma cube (hb : 0 ≤ β) : root β ^ 3 = β := by
  rw [root,← Real.rpow_mul_natCast hb]
  norm_num

lemma big (hb : coefficient^3 ≤ β) : coefficient ≤ root β := by
  have hc : 0 ≤ coefficient := by norm_num [coefficient]
  have hp := (pow_nonneg hc 3).trans hb
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0)
    (Real.rpow_nonneg hp _) (hb.trans_eq (cube hp).symm)

def mesh (N : ℕ+) (β : ℝ) := ((N.val:ℝ)⁻¹ + (root β)⁻¹)

lemma reciprocal (hp : 0 < root β) (h : min (N.val:ℝ) (root β) ≤ 2 * L.val) :
    (L.val:ℝ)⁻¹ ≤ 2 * mesh N β := by
  have hx := width_pos L
  have hn := width_pos N
  unfold mesh
  rcases min_le_iff.mp h with h|h
  · refine le_trans (b:=2 * (N.val:ℝ)⁻¹) ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by norm_num))
    field_simp
    rwa [mul_comm _ (2:ℝ)]
  · refine le_trans (b:=2 * (root β)⁻¹) ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by norm_num))
    field_simp
    rwa [mul_comm _ (2:ℝ)]

end ChargeLimit.FlatPressure
