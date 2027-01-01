import ChargeLimit.ProbeOuter

/-! The differentiated tail is negligible with half of the original heat retained. -/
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

variable (D : Expansion N c)

def tail (C κ β t : ℝ) (u : Mark N) (v : Space N → ℝ) (F : Space N) :=
  |u t F| + cost C κ * |D.b t F| + β*|v F * D.l F|

lemma tail_cont (hu : Joint u) (hv : Continuous v) (C κ β t : ℝ) :
    Continuous (tail D C κ β t u v) :=
  ((hu.slice t).abs.add (continuous_const.mul (D.second.slice t).abs)).add
    (continuous_const.mul (hv.mul D.linear).abs)

lemma cross (hC : 0 < C) (he : ∀ F, v F^2 ≤ C * action 1 F) :
    Vanishes 1 (fun F => |v F * D.l F|) := by
  intro ε hε
  filter_upwards [D.stationary (ε^2/C) (by positivity)] with F hl
  rw [abs_of_nonneg (sq_nonneg _),pow_one] at hl
  have ha := Laplace.nonneg (1:GaugeField N) F
  rw [abs_abs,pow_one]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  apply (mul_le_mul (he F) hl (sq_nonneg _) (by positivity)).trans_eq
  field_simp

theorem tail_limit (hc : IsCutoff c) (hu : Joint u) (hz : u 0 1 = 0)
    (hv : Continuous v) (hC : 0 < C) (he : ∀ F, v F^2 ≤ C * action 1 F) (κ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => half p.1 c (tail D C κ p.1 p.2 u v)) both (𝓝 0) := by
  let f := fun t F => |u t F| + cost C κ * |D.b t F|
  have hf : Joint f := hu.cont.abs.add (continuous_const.mul D.second.cont.abs)
  have hf0 : f 0 1 = 0 := by simp [f,hz,D.flat]
  have hl := half_scaled hc (hv.mul D.linear).abs (cross D hC he)
  have h := (hf.half_zero hc hf0).add hl
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun p => ?_)
  have hx := half_linear (hf.slice p.2) (hv.mul D.linear).abs p.1 1 p.1 c
  simp only [one_mul] at hx
  exact hx.symm

end Insertion

end ChargeLimit.Thermal
