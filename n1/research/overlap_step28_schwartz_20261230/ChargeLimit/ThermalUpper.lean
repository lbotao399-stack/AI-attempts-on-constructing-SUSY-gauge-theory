import ChargeLimit.ThermalLower
import ChargeLimit.ThermalTail
import ChargeLimit.ThermalIntegral

/-! Integrate the pointwise estimate and use the scaled vanishing of the first variation. -/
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

lemma major_cont (ε β t : ℝ) : Continuous (D.major ε β t) :=
  (continuous_const.mul (D.linear.pow 2)).add (continuous_const.mul ((D.second.slice t).pow 2))

lemma half_major (hc : IsCutoff c) (ε : ℝ) :
    Tendsto (fun p : ℝ × ℝ => half p.1 c (D.major ε p.1 p.2)) both (𝓝 0) := by
  have hf : Continuous (fun F => D.l F ^ 2) := D.linear.pow 2
  have hg : Joint (fun t F => D.b t F ^ 2) := D.second.cont.pow 2
  have hz : D.b 0 1 ^ 2 = 0 := by rw [D.flat]; norm_num
  have h := (half_scaled hc hf D.stationary).add ((hg.half_zero hc hz).const_mul ε⁻¹)
  rw [mul_zero,add_zero] at h
  exact h.congr' (Eventually.of_forall fun p =>
    (half_linear hf (hg.slice p.2) p.1 p.1 ε⁻¹ c).symm)

lemma compensated (hc : IsCutoff c) (hb : 0 < β) (hε : 0 < ε) {M : ℝ}
    (hm : ∀ F, |D.q t F| ≤ M) (ha : ∀ F, |D.change t F| ≤ action 1 F / 2 + ε * t^2) :
    D.relative β t ≤ D.linearized β t + (size β t * Real.exp (2*(ε*size β t)) * (2*M))
        * half β c (D.major ε β t) :=
  compare hc (D.rel_cont β t) (D.lin_cont β t) (D.major_cont ε β t)
    (fun F => D.pointwise hb hε ((le_abs_self _).trans (hm F)) (ha F))

theorem upper (hc : IsCutoff c) (hε : 0 < ε) :
    ∀ᶠ p in both, D.relative p.1 p.2 ≤ Real.exp (4*(ε * size p.1 p.2)) := by
  obtain ⟨M,_,hM⟩ := D.cutoff.bounded
  have ht := (D.half_major hc ε).const_mul (2*M)
  rw [mul_zero] at ht
  filter_upwards [pos,small.eventually hM,small.eventually (D.absorb hε),
    ht.eventually (gt_mem_nhds hε),(D.error_zero hc).eventually (gt_mem_nhds hε)]
      with p hb hm ha hh he
  apply (D.compensated hc hb hε hm ha).trans
  have hs := size_nn hb p.2
  apply le_trans _ (exponent_upper (mul_nonneg hε.le hs))
  rw [D.identity hc hb,mul_assoc (size p.1 p.2 * _) (2*M)]
  apply add_le_add
  · rw [mul_comm ε]
    exact add_le_add_right (mul_le_mul_of_nonneg_left he.le hs) _
  rw [mul_comm (Real.exp _),mul_assoc ε]
  linarith only [mul_le_mul_of_nonneg_left hh.le
    (mul_nonneg hs (Real.exp_pos (2 * (ε * size p.1 p.2))).le)]

end Expansion

end ChargeLimit.Thermal
