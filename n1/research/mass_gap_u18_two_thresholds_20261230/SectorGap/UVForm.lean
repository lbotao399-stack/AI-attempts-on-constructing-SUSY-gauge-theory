import SectorGap.Concentration
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simultaneous convergence on a finite space of labels

Almost-everywhere extraction for a scalar error comes before varying either
vector of the Hermitian form. No countability assumption on the scalars.
-/

noncomputable section

open scoped InnerProductSpace Topology
open MeasureTheory Filter

namespace SectorGap.UV

variable {m d : ℕ} {E H : Type*} [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two-point function of a finite family of smears. -/
def gram (A : Fin m → E →ₗ[ℂ] H) : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w => ∑ b, ⟪A b v, A b w⟫_ℂ)
    (by intros; simp [inner_add_left, Finset.sum_add_distrib])
    (by intros; simp [inner_smul_left, Finset.mul_sum])
    (by intros; simp [inner_add_right, Finset.sum_add_distrib])
    (by intros; simp [inner_smul_right, Finset.mul_sum])

theorem on_basis {X : ℕ → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {Γ : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    (u : Basis (Fin d) ℂ E)
    (h : ∀ i j, Tendsto (fun q => X q (u i) (u j)) atTop (𝓝 (Γ (u i) (u j))))
    (W V : E) : Tendsto (fun q => X q W V) atTop (𝓝 (Γ W V)) := by
  have hv (i) : Tendsto (fun q => X q (u i) V) atTop (𝓝 (Γ (u i) V)) := by
    rw [← u.sum_repr V]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact tendsto_finset_sum _ fun j _ => (h i j).const_mul _
  rw [← u.sum_repr W]
  simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact tendsto_finset_sum _ fun i _ => (hv i).const_mul _

/-- A single subsequence works for all entries. -/
theorem choose {ι Λ : Type*} [Fintype ι] [MeasurableSpace Λ] {μ : Measure Λ}
    {Y : ℕ → ι → Λ → ℂ} {c : ι → ℂ}
    (int : ∀ q, Integrable (fun a => ∑ i, ‖Y q i a - c i‖ ^ 2) μ)
    (lim : Tendsto (fun q => ∫ a, ∑ i, ‖Y q i a - c i‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ a ∂μ, ∀ i,
      Tendsto (fun k => Y (p k) i a) atTop (𝓝 (c i)) := by
  obtain ⟨_, p, _, hp, good⟩ := diagonal_cost
    (E := fun _ q a => ∑ i, ‖Y q i a - c i‖ ^ 2) (r := fun _ => 0)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => int) (fun _ => lim) tendsto_const_nhds
  refine ⟨p, hp, good.mono ?_⟩
  intro a ha i
  have sq : Tendsto (fun k => ‖Y (p k) i a - c i‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun _ => sq_nonneg _) (fun k => Finset.single_le_sum (f := fun t =>
        ‖Y (p k) t a - c t‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have err : Tendsto (fun k => Y (p k) i a - c i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)]
      using (Real.continuous_sqrt.tendsto 0).comp sq
  simpa only [sub_add_cancel, zero_add] using err.add_const (c i)

end SectorGap.UV
#print axioms SectorGap.UV.gram
#print axioms SectorGap.UV.on_basis
#print axioms SectorGap.UV.choose
