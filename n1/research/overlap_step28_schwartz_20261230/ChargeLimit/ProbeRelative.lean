import ChargeLimit.ProbeRules

/-! A strictly positive reference factor absorbs nearby jets at a cost exponential in the distance. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


lemma Jet.relative {a : ℝ} (ha : 0 < a) (hK : 1 ≤ K) (hb : A ≤ a*K)
    (h0 : a ≤ f 0) (h : ∀ z, ‖z‖ ≤ ‖x‖ → Jet f z A 1) :
    Jet f x (f 0 * Real.exp (K * ‖x‖)) K := by
  have hp := ha.trans_le h0
  have hn := zero_le_one.trans hK
  have hq := hb.trans (mul_le_mul_of_nonneg_right h0 hn)
  refine ⟨(h x le_rfl).smooth,by positivity,hn,fun n hN => ?_⟩
  by_cases hz : n = 0
  · subst n
    have hd := abs_le.mp (Jet.oscillation h)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K * ‖x‖)) hp.le)
    have hm := mul_le_mul_of_nonneg_right hq (norm_nonneg x)
    rw [abs_le]
    constructor <;> linarith
  have hd := (h x le_rfl).norm n hN
  rw [one_pow,mul_one] at hd
  refine (hd.trans hq).trans (mul_le_mul ?_ (le_self_pow₀ hK hz) hn (by positivity))
  exact le_mul_of_one_le_right hp.le (Real.one_le_exp (by positivity))

end ChargeLimit.Laplace.Probe
