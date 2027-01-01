import ChargeLimit.ThermalLinear
import ChargeLimit.ThermalScalar

/-! A lower exponential bound from one affine minorant, valid at arbitrary beta times amplitude squared. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Expansion
variable (D : Expansion N c)

lemma order {f g : Space N → ℝ} (hc : IsCutoff c) (β : ℝ) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ F, f F ≤ g F) : mean β c f ≤ mean β c g := by
  refine div_le_div_of_nonneg_right (integral_mono (Laplace.weighted_int β hf)
    (Laplace.weighted_int β hg) ?_) (Laplace.positive _ hc N).le
  exact fun F => mul_le_mul_of_nonneg_right (h F) (Real.exp_pos _).le

lemma affine (hc : IsCutoff c) (β t d : ℝ) :
    Real.exp (-d) * (D.linearized β t + d * D.mass β t) ≤ D.relative β t := by
  have he : Continuous (fun F => d * D.q t F) := continuous_const.mul (D.cutoff.slice t)
  rw [linearized,mass,relative,← Laplace.scale_mean,← Laplace.add _ _ (D.lin_cont β t) he,
    ← Laplace.scale_mean]
  apply order hc β (continuous_const.mul ((D.lin_cont β t).add he)) (D.rel_cont β t)
  intro F
  have h := mul_le_mul_of_nonneg_left (tangent (D.increment β t F) d) (D.sign t F)
  simp only [Pi.mul_apply,Pi.add_apply]
  linarith only [h]

theorem lower (hc : IsCutoff c) (hε : 0 < ε) :
    ∀ᶠ p in both, Real.exp (-(2*(ε * size p.1 p.2))) ≤ D.relative p.1 p.2 := by
  filter_upwards [pos,(D.mass_limit hc).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),(D.error_zero hc).eventually
    (lt_mem_nhds (neg_lt_zero.mpr hε))] with p hb hm he
  refine le_trans ?_ (D.affine hc p.1 p.2 (2*(ε*size p.1 p.2)))
  apply le_mul_of_one_le_right (Real.exp_pos _).le
  rw [D.identity hc hb]
  have hs := size_nn hb p.2
  linarith only [mul_le_mul_of_nonneg_left he.le hs,
    mul_le_mul_of_nonneg_left hm.le (mul_nonneg hε.le hs)]

end Expansion

end ChargeLimit.Thermal
