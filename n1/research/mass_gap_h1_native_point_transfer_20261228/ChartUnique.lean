import D4Bridge.ChartCoefficients

/-! The overlap of the two spinor charts detects every vector coefficient, including when several orbit terms have the same powers. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {I K : Type} [Fintype I] [Fintype K]
theorem chart_bound (a : I → ℕ) (k : I) : a k ≤ ∑ i, a i :=
  Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem chart_unique {a b : I → ℕ} {p q : K → ℕ} {u : I → V} {v : K → V}
    (h : ∀ z : ℂ, z ≠ 0 → chartSum a b u z = chartSum p q v z)
    (x y : ℕ) : chartCoeff a b u x y = chartCoeff p q v x y := by
  let m := (∑ k, a k) + (∑ k, b k) + (∑ k, p k) + (∑ k, q k) + x + y + 1
  have l := group_chart a b u (m := m) (fun k => by have := chart_bound a k; omega)
    (fun k => by have := chart_bound b k; omega)
  have r := group_chart p q v (m := m) (fun k => by have := chart_bound p k; omega)
    (fun k => by have := chart_bound q k; omega)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let c (i j : Fin m) := φ (chartCoeff a b u i.val j.val - chartCoeff p q v i.val j.val)
  refine spin_coefficients (c := c) (isOpen_ne_fun continuous_id continuous_const)
    (show {z : ℂ | z ≠ 0}.Nonempty from ⟨1,one_ne_zero⟩) ?_ ⟨x,by omega⟩ ⟨y,by omega⟩
  intro z hz
  have e := congrArg φ (sub_eq_zero.mpr (((l z).trans (h z hz)).trans (r z).symm))
  simp only [map_sub,map_sum,map_smul,smul_eq_mul,map_zero] at e
  rw [← e]
  simp only [spinPolynomial,c,map_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

#print axioms XuGap.NativeSchwartz.chart_bound
#print axioms XuGap.NativeSchwartz.chart_unique
end XuGap.NativeSchwartz
