import TargetThinOrders.Factors

/-! Imaginary roots enforce a stride-two inward inequality before field integration. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter Polynomial TargetMassCoefficients
open scoped Topology ComplexOrder
variable {p : ℂ[X]} {t A : ℝ} {k : ℕ}
theorem polynomial_shape (p : ℂ[X])
    (hp : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < p.eval (t : ℂ))
    (hi : ∀ z, IsRoot p z → z.re = 0) : Shape (row p) := by
  induction p using WellFounded.induction (measure (fun p : ℂ[X] => p.natDegree)).wf with
  | h p ih =>
    have h1 := hp 1 one_pos le_rfl
    by_cases hd : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hd, eval_C] at h1
      have e : row p = fun i => if i = 0 then (p.coeff 0).re else 0 := by
        funext i
        rw [row, eq_C_of_natDegree_eq_zero hd]
        simp [coeff_C, apply_ite Complex.re]
      rw [e]
      exact single _ (Complex.nonneg_iff.mp h1.le).1
    obtain ⟨f, ⟨q,rfl⟩, df,hf,hpos⟩ := factor_shape hp hi hd
    apply hf
    have fn : f ≠ 0 := by intro e; simp [e] at df
    have qn : q ≠ 0 := by intro e; simp [e] at h1
    have dfq : q.natDegree < (f * q).natDegree := by
      rw [natDegree_mul fn qn]
      omega
    refine ih q dfq ?_ ?_
    · intro t ht hle
      have h := hp t ht hle
      rw [eval_mul] at h
      exact residual_pos (hpos t ht hle) h
    · intro z hz
      apply hi z
      rw [IsRoot, eval_mul, show eval z q = 0 from hz, mul_zero]

open Paper TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
theorem point_shape {N : ℕ+} (cut : Paper.Lattice N) (U : GaugeField N) (h : Regular U) :
    Shape (row (point cut U)) := by
  refine polynomial_shape _ ?_ (point_axis cut U h)
  intro t ht hle
  rw [point_real cut U h]
  exact gluino_pos cut U h ht hle

end
end TargetThinOrders

#print axioms TargetThinOrders.polynomial_shape
#print axioms TargetThinOrders.point_shape
