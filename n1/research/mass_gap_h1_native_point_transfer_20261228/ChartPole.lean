import D4Bridge.SpinCharts

/-! Recover the missing pole from the same overlap identity, including the terms of degree four. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {I K : Type} [Fintype I] [Fintype K]
theorem chart_origin (a b : I → ℕ) (u : I → V) :
    chartSum a b u 0 = chartCoeff a b u 0 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases x : a k = 0 <;> by_cases y : b k = 0 <;> simp [x,y,zero_pow]

theorem chart_last (u : Fin 5 → V) :
    quarticMap u (dottedQuartic (spinUnit 1)) = u 4 := by
  change (∑ i, dottedQuartic (spinUnit 1) (0,i) • u i) = _
  rw [Finset.sum_eq_single (4 : Fin 5)]
  · norm_num [show (4 : Fin 5).val = 4 by rfl, dottedQuartic,spinPowers,spinUnit,Pi.single_apply]
  · intro i _ hi
    fin_cases i <;> norm_num [dottedQuartic,spinPowers,spinUnit,Pi.single_apply] at *
    exact (hi rfl).elim
  · simp

theorem chart_pole {a b : I → ℕ} {p q : K → ℕ} {u : I → V} {v : K → V}
    (h : ∀ z : ℂ, z ≠ 0 → chartSum a b u z = (conj z)^4 • chartSum p q v z⁻¹) :
    chartSum p q v 0 =
      quarticMap (fun j => chartCoeff a b u 0 j.val) (dottedQuartic (spinUnit 1)) := by
  let d := ∑ i, p i
  let e := ∑ i, q i
  have c := chart_unique (clear_chart h (chart_bound p) (chart_bound q)) (d+0) (e+4)
  change chartCoeff (fun k => d+a k) (fun k => e+b k) u (d+0) (e+4) =
    chartCoeff (fun k => d-p k) (fun k => e+4-q k) v d (e+4) at c
  rw [chart_origin,chart_last]
  change chartCoeff p q v 0 0 = chartCoeff a b u 0 4
  simp only [chartCoeff,Nat.add_right_inj] at c
  refine Eq.trans ?_ c.symm
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp : p k ≤ d := chart_bound p k
  have hq : q k ≤ e := chart_bound q k
  simp only [show (d-p k = d ∧ e+4-q k = e+4) ↔ (p k = 0 ∧ q k = 0) by omega]

#print axioms XuGap.NativeSchwartz.chart_origin
#print axioms XuGap.NativeSchwartz.chart_last
#print axioms XuGap.NativeSchwartz.chart_pole
end XuGap.NativeSchwartz
