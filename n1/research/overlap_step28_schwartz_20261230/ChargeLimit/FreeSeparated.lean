import ChargeLimit.FreeColors

/-! Resolving the two cross blocks at inverse separation zero.
The extension has an explicit cubic factor in every cross line. -/
noncomputable section
open Paper Matrix Filter Complex
open scoped Real Topology
namespace ChargeLimit.Free
open Tubes

def crossing (a b : Color) (s : ℝ) (x offset : X) : Weyl :=
  (s:ℂ)^3 • line a b (s • x + offset)

def resolved (s : ℝ) (p : Double) : ℂ :=
  four p (fun a d => crossing a d s (p.1.1-p.2.2) (tick 1))
    (fun c b => crossing c b s (p.2.1-p.1.2) (-tick 1))

lemma resolved_zero (p : Double) : resolved 0 p = pair p.1 * pair p.2 := by
  rw [← four_zero]
  simp [resolved,crossing,Pi.zero_def]

lemma scale_tick {t : ℝ} (ht : 0 < t) : t⁻¹ • tick t = tick 1 := by
  ext i
  by_cases hi : i = 3
  · subst i
    rw [PiLp.smul_apply,tick_time,tick_time,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  · simp [tick,hi]

lemma resolved_at {t : ℝ} (ht : 0 < t) (p : Double) :
    resolved t⁻¹ p = doubled t p := by
  unfold resolved doubled
  congr 1
  · funext a d
    rw [← line_scale a d (inv_pos.mpr ht),smul_add,scale_tick ht]
    rfl
  · funext c b
    rw [← line_scale c b (inv_pos.mpr ht),smul_sub,scale_tick ht,sub_eq_add_neg]
    rfl

theorem line_continuous (a b : Color) {x : X} (hx : x ≠ 0) : ContinuousAt (line a b) x := by
  by_cases h : a = b
  · have h₁ : Continuous slash := by
      unfold slash
      fun_prop
    have h₂ : (π:ℂ)^2 * (‖x‖:ℂ)^4 ≠ 0 := by
      exact_mod_cast (show π^2 * ‖x‖^4 ≠ (0:ℝ) from by positivity)
    rw [show line a b = propagator by funext y; exact if_pos h]
    unfold propagator
    exact ((show Continuous (fun y : X => (π:ℂ)^2 * (‖y‖:ℂ)^4) by fun_prop).continuousAt.inv₀
      h₂).smul h₁.continuousAt
  · rw [show line a b = fun _ => 0 by funext y; exact if_neg h]
    exact continuousAt_const

lemma det_continuous {α : Type} [TopologicalSpace α] {x : α}
    {A B C D : α → Weyl} (ha : ContinuousAt A x) (hb : ContinuousAt B x)
    (hc : ContinuousAt C x) (hd : ContinuousAt D x) :
    ContinuousAt (fun z => (fromBlocks (A z) (B z) (C z) (D z)).det) x := by
  have h : Continuous (fun z : (Weyl × Weyl) × (Weyl × Weyl) =>
      (fromBlocks z.1.1 z.1.2 z.2.1 z.2.2).det) :=
    (Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).matrix_det
  exact h.continuousAt.comp (f:=fun t => ((A t,B t),(C t,D t))) (x:=x)
    ((ha.prodMk hb).prodMk (hc.prodMk hd))

end ChargeLimit.Free
