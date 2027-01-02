import TargetLocalWard.Quadratic

/-! A finite physical response matrix, with a separate absolute row price and oscillation price. The latter compares actual coefficients before the coarse direction is chosen. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
variable {I : Type*} [Fintype I]

def fromRows (A : Fin 3 → Edge N → I → ℝ) : (I → ℝ) →L[ℝ] Frame N :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun e =>
    ∑ i, A a e i • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)

theorem fromRows_apply (A : Fin 3 → Edge N → I → ℝ) (u : I → ℝ) (a : Fin 3) (e : Edge N) :
    fromRows A u a e = ∑ i, A a e i * u i := by
  simp [fromRows]

theorem dot_le (v u : I → ℝ) :
    ‖∑ i, v i * u i‖ ≤ (∑ i, ‖v i‖) * ‖u‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)

theorem fromRows_le {A : Fin 3 → Edge N → I → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ a e, ∑ i, ‖A a e i‖ ≤ r) : ‖fromRows A‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun u => ?_
  have h0 := mul_nonneg hr (norm_nonneg u)
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun a =>
    (pi_norm_le_iff_of_nonneg h0).mpr fun e => ?_
  rw [fromRows_apply]
  exact (dot_le _ _).trans (mul_le_mul_of_nonneg_right (ha _ _) (norm_nonneg _))

theorem fromRows_osc {P : Set (Edge N)} {A : Fin 3 → Edge N → I → ℝ} {s : ℝ}
    (D : Fin 3 → Fin 4 → I → ℝ)
    (ha : ∀ a, ∀ e ∈ P, ∑ i, ‖A a e i - D a e.2 i‖ ≤ s) : Oscillation P (fromRows A) s := by
  intro u
  refine ⟨fun a j => ∑ i, D a j i * u i,fun a e he => ?_⟩
  rw [fromRows_apply,← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  exact (dot_le (fun i => A a e i - D a e.2 i) u).trans
    (mul_le_mul_of_nonneg_right (ha a e he) (norm_nonneg _))

end
end TargetLocalWard

#print axioms TargetLocalWard.fromRows
#print axioms TargetLocalWard.fromRows_apply
#print axioms TargetLocalWard.dot_le
#print axioms TargetLocalWard.fromRows_le
#print axioms TargetLocalWard.fromRows_osc
