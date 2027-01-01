import ChargeLimit.ProbeBalance

/-! The region where the mark is small relative to the full translated cutoff. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Insertion
variable {v : Space N → ℝ} {u : Mark N} {C a x l b y : ℝ}

lemma tube {P : ℝ → Space N → Prop} (h : ∀ᶠ z : ℝ × Space N in 𝓝 (0,1), P z.1 z.2) (κ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ F, action 1 F ≤ 2*(κ*t^2) → P t F := by
  apply uniform
  intro F
  by_cases e : F = 1
  · subst F
    exact h.mono (fun _ h _ => h)
  have hp : 0 < action 1 F := (Laplace.nonneg _ _).lt_of_ne
    fun he => e (Laplace.isolated he.symm)
  have ht : Continuous (fun z : ℝ × Space N => 2*(κ*z.1^2)) :=
    continuous_const.mul (continuous_const.mul (continuous_fst.pow _))
  have h0 : 2*(κ*(0:ℝ)^2) < action 1 F := by simpa using hp
  exact (Tendsto.eventually_lt (ht.tendsto (0,F))
    (((Laplace.action_cont _).comp continuous_snd).tendsto (0,F)) h0).mono
    fun _ he hle => False.elim (not_le.mpr he hle)

lemma inner (D : Expansion N c) (hc : IsCutoff c) (hu : Joint u) (hz : u 0 1 = 0)
    (hC : 0 < C) (hv : ∀ F, v F ^ 2 ≤ C * action 1 F) (hε : 0 < ε) :
    ∃ κ > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ F, action 1 F ≤ 2*(κ*t^2) →
      |v F + t*u t F| ≤ (ε*|t|)*D.q t F := by
  let q := prefactor c (1:GaugeField N) 1
  have hq : 0 < q := Laplace.pre_pos hc N
  let r := ε*q/4
  have hr : 0 < r := by unfold r; positivity
  let κ := r^2/(2*C)
  have hk : 0 < κ := by unfold κ; positivity
  have he : 2*C*κ = r^2 := mul_div_cancel₀ _ (by positivity)
  have h0 : q/2 < D.q 0 1 := by rw [D.initial]; exact half_lt_self hq
  have h1 : |u 0 1| < r := by rwa [hz,abs_zero]
  refine ⟨κ,hk,?_⟩
  filter_upwards [tube (P:=fun t F => q/2 < D.q t F ∧ |u t F| < r)
    ((D.cutoff.cont.continuousAt.eventually (lt_mem_nhds h0)).and
      (hu.cont.abs.continuousAt.eventually (gt_mem_nhds h1))) κ] with t h F ha
  have hv' : |v F| ≤ r*|t| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_abs,← he]
    exact (hv F).trans ((mul_le_mul_of_nonneg_left ha hC.le).trans_eq (by ring))
  obtain ⟨hq',hu'⟩ := h F ha
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply (add_le_add hv' (mul_le_mul_of_nonneg_left hu'.le (abs_nonneg t))).trans
  unfold r
  linarith only [mul_le_mul_of_nonneg_left hq'.le (by positivity : 0 ≤ ε*|t|)]

end Insertion

end ChargeLimit.Thermal
