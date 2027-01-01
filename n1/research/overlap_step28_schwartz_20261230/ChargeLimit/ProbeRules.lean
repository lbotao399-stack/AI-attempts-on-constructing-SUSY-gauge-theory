import ChargeLimit.ProbeLocal

/-! Summation, oscillation and exponential bounds for jets on a fixed ball. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


lemma Jet.sum {ι : Type} (s : Finset ι) {u : ι → E → ℝ} {w : ι → ℝ}
    (h : ∀ i ∈ s, Jet (u i) x (w i) 1) :
    Jet (fun z => ∑ i ∈ s, u i z) x (∑ i ∈ s, w i) 1 := by
  refine ⟨ContDiff.sum (fun i hi => (h i hi).smooth),
    Finset.sum_nonneg (fun i hi => (h i hi).a),zero_le_one,fun n hn => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (contDiff_infty.mp (h i hi).smooth n).contDiffAt),
    Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).norm n hn)

lemma Jet.oscillation (h : ∀ z, ‖z‖ ≤ ‖x‖ → Jet f z A 1) :
    |f x - f 0| ≤ A * ‖x‖ := by
  have he := variation (h x le_rfl).smooth (x:=0) (y:=x) (r:=‖x‖) (B:=A)
    (fun z hz => ?_) (by rw [sub_zero])
  · simpa only [sub_zero,Real.norm_eq_abs] using he
  rw [sub_zero] at hz
  simpa only [norm_iteratedFDeriv_one,one_pow,mul_one] using
    (h z hz).norm 1 (by decide)

lemma Jet.damped (h : Jet f x A 1) {β : ℝ} (hb : 0 ≤ β) :
    Jet (fun z => Real.exp (-β * f z)) x (6 * Real.exp (-β * f x)) (1 + β*A) := by
  have hn := mul_nonneg hb h.a
  apply Jet.exp (f:=(-β) • f) (contDiff_const.smul h.smooth) (by positivity)
  intro n hn' hl
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp h.smooth n).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hb]
  have ht := h.norm n hl
  rw [one_pow,mul_one] at ht
  refine (mul_le_mul_of_nonneg_left ht hb).trans ?_
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right hn) (by omega))

lemma Jet.inflate (h : Jet f x A K) {D : ℝ} (hD : 1 ≤ D) (hL : 0 ≤ L) (hk : K ≤ L * D) :
    Jet f x (A * D^3) L := by
  refine ⟨h.smooth, mul_nonneg h.a (by have := zero_le_one.trans hD; positivity),
    hL,fun n hn => ?_⟩
  refine ((h.norm _ hn).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.k hk _) h.a)).trans ?_
  rw [mul_pow,← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hD hn) h.a) (pow_nonneg hL _)

end ChargeLimit.Laplace.Probe
