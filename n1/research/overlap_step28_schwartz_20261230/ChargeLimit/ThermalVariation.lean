import ChargeLimit.ThermalJoint

/-! Variational control of the linear term. Compare with the true constrained minimum at a field-dependent parameter. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

variable {f g : Mark N} {v w : Space N → ℝ}

structure Phase (N : ℕ+) where
  l : Space N → ℝ
  b : Mark N
  linear : Continuous l
  second : Joint b
  vanish : l 1 = 0
  flat : b 0 1 = 0
  minimum : ∀ η > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ F,
    0 ≤ action 1 F + t * (l F + t * b t F) + η * t^2

namespace Phase
variable (D : Phase N)

def change (t : ℝ) (F : Space N) := t * (D.l F + t * D.b t F)

lemma cont : Joint D.change :=
  (Joint.id N).mul ((Joint.const D.linear).add ((Joint.id N).mul D.second))

lemma zero (F : Space N) : D.change 0 F = 0 := by simp [change]

lemma trial {a x y t η : ℝ} (hη : 0 < η) (ht : t = -x / (4*η)) (hy : y ≤ η)
    (h : 0 ≤ a + t * (x + t*y) + η*t^2) : x^2 ≤ 8*η*a := by
  have he : 0 ≤ a + t*x + 2*η*t^2 := by
    nlinarith only [h,mul_le_mul_of_nonneg_right hy (sq_nonneg t)]
  rw [ht] at he
  field_simp at he
  linarith

theorem stationary : Vanishes 1 (fun F => D.l F ^ 2) := by
  intro ε hε
  let η := ε/8
  let t := fun F => -D.l F / (4*η)
  have hη : 0 < η := by unfold η; positivity
  have ht : Tendsto t (𝓝 1) (𝓝 0) := by
    have h : Continuous t := D.linear.neg.div_const _
    have he : t 1 = 0 := by simp [t,D.vanish]
    exact he ▸ h.tendsto 1
  have hb : Tendsto (fun F => D.b (t F) F) (𝓝 1) (𝓝 0) := by
    have h := (D.second.cont.tendsto (0,1)).comp (ht.prodMk_nhds tendsto_id)
    rwa [D.flat] at h
  filter_upwards [ht.eventually (D.minimum η hη),hb.eventually (gt_mem_nhds hη)] with F he hb'
  rw [abs_of_nonneg (sq_nonneg _),pow_one]
  exact (trial hη rfl hb'.le (he F)).trans_eq (by unfold η; ring)

end Phase

end ChargeLimit.Thermal
