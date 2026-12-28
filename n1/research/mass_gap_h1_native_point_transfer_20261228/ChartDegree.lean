import D4Bridge.ChartUnique

/-! The change of chart is the conjugate fourth power. Clearing denominators rules out all positive undotted degrees and every dotted degree above four. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {I K : Type} [Fintype I] [Fintype K]
theorem cancel_chart_power (z : ℂ) (hz : z ≠ 0) (m j : ℕ) (hj : j ≤ m) :
    z^m * z⁻¹^j = z^(m-j) := by
  rw [inv_pow,pow_sub₀ _ hz hj]

theorem clear_chart {a b : I → ℕ} {p q : K → ℕ} {u : I → V} {v : K → V}
    (h : ∀ z : ℂ, z ≠ 0 → chartSum a b u z = (conj z)^4 • chartSum p q v z⁻¹)
    {d e : ℕ} (hp : ∀ k, p k ≤ d) (hq : ∀ k, q k ≤ e)
    (z : ℂ) (hz : z ≠ 0) :
    chartSum (fun k => d+a k) (fun k => e+b k) u z =
    chartSum (fun k => d-p k) (fun k => e+4-q k) v z := by
  have he := congrArg (fun w => (z^d * (conj z)^e) • w) (h z hz)
  calc
    _ = (z^d * (conj z)^e) • chartSum a b u z := by
      simp only [chartSum,Finset.smul_sum,smul_smul,pow_add]
      exact Finset.sum_congr rfl fun i _ => by congr 1; ring
    _ = _ := he
    _ = _ := by
      simp only [chartSum,Finset.smul_sum,smul_smul,map_inv₀]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← cancel_chart_power z hz d _ (hp i),
        ← cancel_chart_power (conj z) (by simp [hz]) (e+4) _ (by have := hq i; omega),pow_add]
      congr 1
      ring

theorem chart_degree {a b : I → ℕ} {p q : K → ℕ} {u : I → V} {v : K → V}
    (h : ∀ z : ℂ, z ≠ 0 → chartSum a b u z = (conj z)^4 • chartSum p q v z⁻¹)
    {i j : ℕ} (bad : i ≠ 0 ∨ 4 < j) : chartCoeff a b u i j = 0 := by
  let d := ∑ i, p i
  let e := ∑ i, q i
  have c := chart_unique (clear_chart h (chart_bound p) (chart_bound q)) (d+i) (e+j)
  simp only [chartCoeff,d,e,Nat.add_right_inj] at c
  refine c.trans (Finset.sum_eq_zero fun k _ => ?_)
  exact if_neg (by omega)

#print axioms XuGap.NativeSchwartz.cancel_chart_power
#print axioms XuGap.NativeSchwartz.clear_chart
#print axioms XuGap.NativeSchwartz.chart_degree
end XuGap.NativeSchwartz
