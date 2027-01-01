import ChargeLimit.BLResolvent

/-! Weighted covariance and the two-point form without normalization or hidden nonvanishing assumptions. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Grid

variable {I Ω : Type} {G : Grid I Ω} {i j : I} {x y : Ω} {f g u : Ω → ℝ}
variable {a : I → Ω → ℝ} {w : Ω → ℝ}
variable [Fintype I] [Fintype Ω]
variable {m : I → ℝ} {κ : ℝ}

lemma Rates.mixed (h : G.Rates w a) (hm : ∀ i, 0 < m i)
    (u g : Ω → ℝ) (κ : ℝ) :
    |2 * κ * G.form w g u| ≤ κ^2 * G.energy w m u + G.energy w (fun i => (m i)⁻¹) g := by
  simp only [form,energy,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_))
  have hw := h.weight (G.step i x)
  rw [show 2*κ*(w (G.step i x) * G.D i g x * G.D i u x) =
    w (G.step i x) * (2*κ*(G.D i u x * G.D i g x)) by ring,abs_mul,abs_of_pos hw]
  exact (mul_le_mul_of_nonneg_left (young (hm i)) hw.le).trans_eq (by ring)

def weighted (w f : Ω → ℝ) := ∑ x, w x * f x

def deviation (w f g : Ω → ℝ) :=
  (∑ x, w x) * pairing w f g - weighted w f * weighted w g

lemma Rates.center {b : ℝ} (h : G.Rates w a) (hf : ∀ x, G.generator a u x = f x - b) (g : Ω → ℝ) :
    deviation w f g = (∑ x, w x) * G.form w g u := by
  have he := h.stationary u
  simp only [hf,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sub_eq_zero] at he
  have hh : G.form w g u = pairing w f g - weighted w g * b := by
    rw [← h.apply,pairing,pairing,weighted,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hf]; ring
  rw [deviation,hh,show weighted w f = _ from he]
  ring

theorem Rates.covariance (h : G.Rates w a) (hc : G.Connected) (hm : ∀ i, 0 < m i)
    (hk : 0 ≤ κ) (hl : G.Lower w a m κ) (f g : Ω → ℝ) :
    2 * κ * |deviation w f g| ≤
      (∑ x, w x) * (G.energy w m f + G.energy w (fun i => (m i)⁻¹) g) := by
  obtain ⟨u,b,hf⟩ := h.poisson hc f
  have hr := h.resolvent (fun i => (hm i).le) hk hl u
  rw [of_solution hf] at hr
  have hw := Finset.sum_nonneg (s:=Finset.univ) fun x _ => (h.weight x).le
  rw [h.center hf,abs_mul,abs_of_nonneg hw,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [← abs_of_nonneg (show 0 ≤ 2 * κ by positivity),← abs_mul]
  exact (h.mixed hm u g κ).trans (add_le_add_left hr _)

end ChargeLimit.Brascamp.Grid
