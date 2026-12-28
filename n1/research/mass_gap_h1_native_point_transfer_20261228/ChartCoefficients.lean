import XuGap.SpinPolynomial

/-! Coefficient comparison for two finite expansions in z and its complex conjugate. Coefficients can lie in any complex vector space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {I K : Type} [Fintype I] [Fintype K]
def chartCoeff (a b : I → ℕ) (u : I → V) (i j : ℕ) :=
  ∑ k, if a k = i ∧ b k = j then u k else 0

def chartSum (a b : I → ℕ) (u : I → V) (z : ℂ) :=
  ∑ k, (z^(a k) * (conj z)^(b k)) • u k

theorem group_chart (a b : I → ℕ) (u : I → V) {m : ℕ}
    (ha : ∀ k, a k < m) (hb : ∀ k, b k < m) (z : ℂ) :
    (∑ i : Fin m, ∑ j : Fin m, (z^i.val * (conj z)^j.val) • chartCoeff a b u i.val j.val)
      = chartSum a b u z := by
  simp only [chartCoeff,Finset.smul_sum,chartSum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (i : Fin m) (j : Fin m) =>
    ∑ k, (z^i.val * (conj z)^j.val) • (if a k = i.val ∧ b k = j.val then u k else 0))]
  simp_rw [show ∀ (j : Fin m),
    (∑ i : Fin m, ∑ k, (z^i.val * (conj z)^j.val) •
      (if a k = i.val ∧ b k = j.val then u k else 0)) = _ from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (⟨b k,hb k⟩ : Fin m)]
  · rw [Finset.sum_eq_single (⟨a k,ha k⟩ : Fin m)]
    · simp
    · intro i _ h
      have ne : a k ≠ i.val := fun e => h (Fin.ext e.symm)
      simp [ne]
    · simp
  · intro j _ h
    have ne : b k ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [ne]
  · simp

#print axioms XuGap.NativeSchwartz.chartCoeff
#print axioms XuGap.NativeSchwartz.chartSum
#print axioms XuGap.NativeSchwartz.group_chart
end XuGap.NativeSchwartz
