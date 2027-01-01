import SlopeSelection.Poles

/-! Data for one normalized finite-volume holomorphic function in
physical coordinates. The centre can depend on both indices. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

def chart (y t : ℝ) (z : ℂ) := (z - y) / t
def back (y t : ℝ) (w : ℂ) := (y : ℂ) + t * w
def densityCap (B : ℝ) := B / Real.log (3/2)
def regularCap (t B : ℝ) := (2 * densityCap B + analyticCost B) / t

structure Envelope (l r h t V B : ℝ) (f : ℂ → ℂ) where
  y : ℝ
  ht : 0 < t
  hv : 0 < V
  hb : 0 ≤ B
  hh : 0 < h
  small : h ≤ 1
  range : ∀ z ∈ panel l r h, ‖chart y t z‖ ≤ 1/3
  unit : Schur (f ∘ back y t)
  start : Real.exp (-(B*V)) ≤ ‖f y‖
  nz : ∀ x ∈ Icc l r, f x ≠ 0

variable {l r h t V B y : ℝ} {f : ℂ → ℂ}

structure Record (E : Envelope l r h t V B f) where
  q : ℕ
  a : Fin q → ℂ
  g : ℂ → ℂ
  schur : Schur g
  disk : ∀ i, ‖a i‖ ≤ 2/3
  product : ∀ z ∈ ball (0 : ℂ) 1,
    (f ∘ back E.y t) z = (∏ i, factor (a i) z) * g z
  nz : ∀ z ∈ closedBall (0 : ℂ) (2/3), g z ≠ 0
  count : q / V ≤ densityCap B
  deficit : -Real.log ‖g 0‖ ≤ B*V

theorem produce (E : Envelope l r h t V B f) : Nonempty (Record E) := by
  have ep : ‖(f ∘ back E.y t) 0‖ ≥ Real.exp (-(B*V)) := by simpa [back] using E.start
  have pp := (Real.exp_pos _).trans_le ep
  obtain ⟨q, a, g, hg, ha, he, hn, hq, h0⟩ := factorization _ E.unit (norm_pos_iff.mp pp)
  have hlog := Real.log_le_log (Real.exp_pos _) ep
  rw [Real.log_exp] at hlog
  refine ⟨⟨q, a, g, hg, ha, he, hn, ?_, ?_⟩⟩
  · have pos : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
    rw [densityCap, div_le_div_iff₀ E.hv pos]
    linarith
  · linarith [Real.log_le_log pp h0]

theorem density_nonneg (b : 0 ≤ B) : 0 ≤ densityCap B :=
  div_nonneg b (Real.log_pos (by norm_num)).le

theorem regular_nonneg (ht : 0 < t) (b : 0 ≤ B) : 0 ≤ regularCap t B := by
  have := density_nonneg b
  unfold regularCap analyticCost
  positivity

theorem chart_back (ht : 0 < t) (y : ℝ) (z : ℂ) : back y t (chart y t z) = z := by
  have n : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold back chart
  field_simp

theorem chart_sub (y : ℝ) (ht : 0 < t) (z a : ℂ) :
    chart y t z - a = (z-back y t a) / t := by
  have n : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold back chart
  field_simp
  ring

theorem chart_diff (y t : ℝ) : Differentiable ℂ (chart y t) :=
  (differentiable_id.sub_const _).div_const _

variable {E : Envelope l r h t V B f}

def pole (d : Record E) (i : Fin d.q) := back E.y t (d.a i)

theorem base_in (E : Envelope l r h t V B f) {x : ℝ} (hx : x ∈ Icc l r) :
    chart E.y t x ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr (lt_of_le_of_lt (E.range _ (bottom_mem hx E.hh)) (by norm_num))

theorem factors_ne (d : Record E) {x : ℝ} (hx : x ∈ Icc l r) (i : Fin d.q) :
    factor (d.a i) (chart E.y t x) ≠ 0 := by
  have a := d.product _ (base_in E hx)
  rw [Function.comp_apply, chart_back E.ht] at a
  have n := E.nz x hx
  rw [a, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at n
  exact n.1 i (Finset.mem_univ _)

theorem no_pole (d : Record E) (i : Fin d.q) (x : ℝ) (hx : x ∈ Icc l r) :
    (x : ℂ) ≠ pole d i := by
  intro e
  unfold pole at e
  apply factors_ne d hx i
  rw [factor, chart_sub _ E.ht, ← e, sub_self, zero_div, zero_div]

end SlopeSelection

#print axioms SlopeSelection.produce
#print axioms SlopeSelection.density_nonneg
#print axioms SlopeSelection.regular_nonneg
#print axioms SlopeSelection.chart_back
#print axioms SlopeSelection.chart_sub
#print axioms SlopeSelection.chart_diff
#print axioms SlopeSelection.base_in
#print axioms SlopeSelection.factors_ne
#print axioms SlopeSelection.no_pole
