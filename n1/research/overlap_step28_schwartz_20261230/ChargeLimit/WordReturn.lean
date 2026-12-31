import ChargeLimit.WordStep

/-! One diagonal Gram limit per finite word sum gives strong
return at the origin. The uniform bound propagates convergence
from these vectors to the completion. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}

namespace ShiftLaw
variable (h : ShiftLaw G S) (C : Carrier G)

include h in
lemma return_estimate (ht : 0 < t) (x : D) :
    ‖C.eval x - C.eval (S t 0 x)‖ ^ 2 ≤ 2 * ((G x x).re - (G x (S t 0 x)).re) := by
  rw [norm_sub_sq (𝕜:=ℂ),C.form,C.square,RCLike.re_to_complex]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (h.contract C ht 0 x) 2]

theorem on_words (x : D) :
    Tendsto (fun t => h.step C t 0 (C.eval x)) (𝓝[>] 0) (𝓝 (C.eval x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := ((h.origin x).const_sub (G x x).re).const_mul 2
  rw [sub_self,mul_zero] at he
  have ht := he.sqrt
  rw [Real.sqrt_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [h.action C ht,norm_sub_rev]
  exact Real.le_sqrt_of_sq_le (h.return_estimate C ht x)

theorem recovery : Recovers (h.step C) := by
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨x,hx⟩ := Metric.denseRange_iff.mp C.words.total v (ε/3) (by positivity)
  filter_upwards [eventually_mem_nhdsWithin,Metric.tendsto_nhds.mp (h.on_words C x)
    (ε/3) (by positivity)] with t ht hv
  have hd : dist (h.step C t 0 v) (h.step C t 0 (C.eval x)) ≤ dist v (C.eval x) := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact contract_vec (h.norm_le C ht 0) _
  have ha := dist_triangle (h.step C t 0 v) (h.step C t 0 (C.eval x)) v
  have hb := dist_triangle (h.step C t 0 (C.eval x)) (C.eval x) v
  rw [dist_comm (C.eval x) v] at hb
  change dist v (C.eval x) < ε/3 at hx
  linarith

theorem equations : Equations (h.step C) where
  join := fun _ _ hs ht => h.compose C hs ht
  reflect := fun _ ht => h.adjoint C ht
  bound := fun _ ht => h.norm_le C ht
  recover := h.recovery C

theorem criterion : StepTest G S ↔ ∃ (R : Spectral.Rep C.H) (hr : Forward R),
    Matches (h.step C) hr.flow := by
  rw [← euclidean_iff,h.test_iff]
  exact ⟨fun d => ⟨h.equations C,d⟩,And.right⟩

end ShiftLaw
end ChargeLimit.Heat
