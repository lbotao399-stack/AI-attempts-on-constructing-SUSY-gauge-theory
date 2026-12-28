import D4Bridge.ChartDegree
import XuGap.DottedQuartic

/-! Extract the five dotted coefficients from the first chart without choosing any spin basis in the field space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {I K : Type} [Fintype I] [Fintype K]
omit [Module ℂ V] in
theorem sum_quartic {m : ℕ} (hm : 5 ≤ m) (f : ℕ → V) (h : ∀ j, 4 < j → f j = 0) :
    (∑ j : Fin m, f j.val) = ∑ j : Fin 5, f j.val := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_subset (Finset.range_mono hm) (fun j _ hj =>
    h j (by simp at hj; omega))).symm

def quarticMap (u : Fin 5 → V) : SpinSlots 1 5 →ₗ[ℂ] V where
  toFun x := ∑ j, x (0,j) • u j
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.smul_sum,smul_smul]

theorem chart_quartic {a b : I → ℕ} {p q : K → ℕ} {u : I → V} {v : K → V}
    (h : ∀ z : ℂ, z ≠ 0 → chartSum a b u z = (conj z)^4 • chartSum p q v z⁻¹) (z : ℂ) :
    chartSum a b u z =
      quarticMap (fun j => chartCoeff a b u 0 j.val) (dottedQuartic (spinLine z)) := by
  let m := (∑ k, a k) + (∑ k, b k) + 5
  let f (j : ℕ) := (conj z)^j • chartCoeff a b u 0 j
  rw [← group_chart a b u (m := m) (fun k => by have := chart_bound a k; omega)
    (fun k => by have := chart_bound b k; omega) z,Finset.sum_eq_single
      (⟨0, by omega⟩ : Fin m)]
  · simp only [pow_zero,one_mul]
    rw [sum_quartic (m := m) (by omega) f (by
      intro j hj
      simp only [f,chart_degree h (i := 0) (Or.inr hj),smul_zero])]
    rw [dottedQuartic_line]
    simp [quarticMap,extremal,f]
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by
      rw [chart_degree h (Or.inl (show i.val ≠ 0 from fun e => hi (Fin.ext e))),smul_zero]
  · simp

#print axioms XuGap.NativeSchwartz.sum_quartic
#print axioms XuGap.NativeSchwartz.quarticMap
#print axioms XuGap.NativeSchwartz.chart_quartic
end XuGap.NativeSchwartz
