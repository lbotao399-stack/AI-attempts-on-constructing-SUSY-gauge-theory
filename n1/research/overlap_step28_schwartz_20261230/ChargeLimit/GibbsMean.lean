import ChargeLimit.GibbsRate

/-! Uniform control of the expected squared displacement by an affine lower support to the exponential. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

variable {hc : IsCutoff c} {t K ε : ℝ}
  (D : Common β ε t K r hc) (H : Estimate β t K r hc V G)

def mean (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (G : Links (Free N)) :=
  ∫ F, weight β c V F * distSq F G ∂law (Free N)

lemma mean_int (hc : IsCutoff c) (β : ℝ) (V : GaugeField N) (G : Links (Free N)) :
    Integrable (fun F => weight β c V F * distSq F G) (law (Free N)) :=
  ((TreeHaar.cont β hc V).mul (dist_cont G)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma den_int (hc : IsCutoff c) (β : ℝ) (V : GaugeField N) :
    Integrable (weight β c V) (law (Free N)) := TreeHaar.integrable β hc V

lemma support (u v : ℝ) : u + (1-v) ≤ Real.exp (-v) * Real.exp u := by
  rw [← Real.exp_add]
  linarith [Real.add_one_le_exp (-v+u)]

include H in
theorem first_moment :
    t*β * mean β c V G ≤ 2*K*(m N:ℝ) * TreeHaar.density β c V := by
  let v := 2*K*(m N:ℝ)
  have hp (F : Links (Free N)) :
      t*β * (weight β c V F * distSq F G) + (1-v)*weight β c V F ≤
        Real.exp (-v) * raised β c V G (t*β) F := by
    unfold raised
    linarith only [mul_le_mul_of_nonneg_left (support (t*β*distSq F G) v) (weight_nonneg hc β V F)]
  have h1 := (mean_int hc β V G).const_mul (t*β)
  have h2 := (den_int hc β V).const_mul (1-v)
  have h3 := (raised_int hc β V G (t*β)).const_mul (Real.exp (-v))
  have he := integral_mono (h1.add h2) h3 hp
  simp only [Pi.add_apply] at he
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul] at he
  change t*β * mean β c V G + (1-v)*TreeHaar.density β c V ≤ Real.exp (-v) * tilt β c V G (t*β) at he
  have hn := he.trans (mul_le_mul_of_nonneg_left (exponential_moment H) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,show -v + 2*K*(m N:ℝ) = 0 from neg_add_cancel v,
    Real.exp_zero,one_mul] at hn
  unfold v at hn
  linarith

include D H in
theorem average_distance :
    Thermal.Model.average β c (fun U => distance U (fill V G)) V / (m N:ℝ) ≤
      (2*K/t) / β := by
  have hp := density_pos D H
  have ht := D.slope
  have hb := D.positive
  have hm := m_pos N
  have he : Thermal.Model.average β c (fun U => distance U (fill V G)) V =
      mean β c V G / TreeHaar.density β c V := by
    simp only [Thermal.Model.average,exact_distance,mean,weight]
  rw [he]
  field_simp
  linarith [first_moment H]

end ChargeLimit.Gibbs
