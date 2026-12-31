import TargetUniformOrder.Density
import TargetUniformOrder.Orders

/-! The physical target integral is Lipschitz on each compact ordered test space. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def target (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V) {k : ℕ}
    (l : Fin k → Paper.Field) (f : TestSpace (Sites k)) : ℂ :=
  ∫ y : Sites k, f y * (∏ i, timeFactor (l i)) *
    G k y fun i => j (TargetReconstruction.unit (l i))

theorem local_integral {D : Sites k → ℂ} (hD : Integrable D)
    (f : TestSpace (Sites k)) : Integrable (fun y => D y * f y) :=
  hD.mul_bdd f.continuous.aestronglyMeasurable
    (Eventually.of_forall (SchwartzMap.norm_le_seminorm ℂ f))

theorem target_bound {o : Ops V} (E : Euclidean o G) {K : Set (Sites k)}
    (hK : IsCompact K) (hO : K ⊆ ordered k) (l : Fin k → Paper.Field) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ testsOn K, ∀ g ∈ testsOn K,
      ‖target G j l f - target G j l g‖ ≤ C * gauge {(0,0)} (f - g) := by
  let D := K.indicator (density G j l)
  have hi : Integrable D := density_on_compact E l hK hO
  have he : ∀ y ∈ K, D y = density G j l y := fun _ hy => indicator_of_mem hy _
  refine ⟨∫ y, ‖D y‖,integral_nonneg (fun _ => norm_nonneg _),fun f hf g hg => ?_⟩
  unfold target
  rw [← reassemble l he f hf,← reassemble l he g hg,← integral_sub
    (local_integral hi f) (local_integral hi g),← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.norm.mul_const _) (Eventually.of_forall fun y => ?_)
  simp only [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (show ‖f y - g y‖ ≤ gauge {(0,0)} (f - g) by
      rw [← sub_apply]
      exact (SchwartzMap.norm_le_seminorm ℂ (f - g) y).trans (lower (Finset.mem_singleton_self _) _))
    (norm_nonneg _)

end
end TargetReconstruction.UniformOrder
