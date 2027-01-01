import ExactContacts.DeflateMass

/-!
# The residue of the propagator is the orthogonal kernel projection
-/

noncomputable section
open Filter Topology Matrix Module
open scoped ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

def regularInverse (D : Matrix I I ℂ) (m : ℝ) :=
  (m:ℂ) • (deformed (D + zeroProjection D) m)⁻¹ + (1-(m:ℂ)) • zeroProjection D

theorem regular_zero (D : Matrix I I ℂ) :
    regularInverse D 0 = zeroProjection D := by simp [regularInverse]

variable (w : star D * (1-D) + star (1-D) * D = 0)
include w

theorem regular_continuous : ContinuousAt (regularInverse D) 0 := by
  have h : ContinuousAt Inv.inv (deformed (D + zeroProjection D) 0) := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (nonzero_near w)
  exact (Complex.continuous_ofReal.continuousAt.smul
    (h.comp (deformed_cont _).continuousAt)).add
      ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).smul continuousAt_const)

theorem residue (u : ∀ᶠ m in 𝓝[>] (0:ℝ), IsUnit (deformed D m)) :
    Tendsto (fun m : ℝ => (m:ℂ) • (deformed D m)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (zeroProjection D)) := by
  have v := tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ))
    (regular_continuous w).tendsto
  rw [regular_zero] at v
  apply v.congr'
  have a := ((deformed_cont _).matrix_det.continuousAt.eventually_ne (nonzero_near w))
  filter_upwards [u,mem_nhdsWithin_of_mem_nhds a] with m e f
  exact (scaled_inverse w (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp e)) f).symm

end ExactContacts.Marked
