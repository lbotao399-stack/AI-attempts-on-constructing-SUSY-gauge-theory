import TargetShortDistance.Bumps

/-! Tensor products of the normalized windows have mass one and small support. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} (p : ℕ) (z : Fin m → Space)

def density (x : Fin m → Space) : ℝ := ∏ i, weight p (z i) (x i)

theorem positive (x : Fin m → Space) : 0 ≤ density p z x :=
  Finset.prod_nonneg fun _ _ => weight_nonneg _ _ _

theorem mass : ∫ x, density p z x = 1 := by
  unfold density
  rw [show (volume : Measure (Fin m → Space)) = Measure.pi (fun _ => volume) from rfl,
    integral_fintype_prod_eq_prod (fun i => weight p (z i))]
  simp [weight_integral]

theorem density_integrable : Integrable (density p z) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun i => weight p (z i))
    fun i => (bump p (z i)).integrable_normed

theorem density_cont : Continuous (density p z) :=
  continuous_finsetProd _ fun i _ => (weight_cont p (z i)).comp (continuous_apply i)

theorem density_support {x : Fin m → Space} (hx : density p z x ≠ 0) :
    dist x z ≤ width p := by
  rw [dist_pi_le_iff (width_pos p).le]
  intro i
  have hi : weight p (z i) (x i) ≠ 0 := by
    intro e
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) e)
  have ht : x i ∈ tsupport (weight p (z i)) := subset_tsupport _ hi
  rwa [weight_support,Metric.mem_closedBall] at ht

end
end TargetReconstruction.ShortTest
