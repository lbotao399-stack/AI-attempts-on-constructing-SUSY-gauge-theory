import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Taking a real derivative inside a closed complex star subalgebra

Real difference quotients are written with their complex scalar casts.
Thus the character acts directly on the subalgebra. There is no choice
of a measurable family of extensions to all bounded operators.
-/
noncomputable section
open Set Topology Filter
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : StarSubalgebra ℂ (H →L[ℂ] H)} {f : ℝ → (H →L[ℂ] H)} {b : H →L[ℂ] H}

theorem Compose.closed_star_derivative (ha : IsClosed (A : Set (H →L[ℂ] H)))
    (hf : ∀ t, f t ∈ A) (hd : HasDerivAt f b 0) : b ∈ A := by
  refine ha.mem_of_tendsto hd.tendsto_slope_zero (Eventually.of_forall fun t => ?_)
  exact (Complex.coe_smul (t⁻¹) (f (0+t) - f 0)) ▸
    A.smul_mem (A.sub_mem (hf _) (hf _)) (t⁻¹:ℝ)

theorem Compose.star_slope (χ : A →⋆ₐ[ℂ] ℂ) (hc : Continuous χ)
    (hf : ∀ t, f t ∈ A) (hb : b ∈ A) (hd : HasDerivAt f b 0) :
    HasDerivAt (fun t => χ ⟨f t,hf t⟩) (χ ⟨b,hb⟩) 0 := by
  let F : ℝ → A := fun t => ⟨f t,hf t⟩
  let slope (t : ℝ) : A := (↑(t⁻¹):ℂ) • (F (0+t) - F 0)
  have hs : Tendsto slope (𝓝[≠] (0:ℝ)) (𝓝 (⟨b,hb⟩ : A)) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun t : ℝ => (↑(t⁻¹):ℂ) • (f (0+t) - f 0)) _ (𝓝 b)
    simp only [Complex.coe_smul]
    exact hd.tendsto_slope_zero
  have hv := (hc.tendsto _).comp hs
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hv.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_def,slope,F,map_smul,map_sub]
  rw [Complex.coe_smul]

#print axioms XuGap.Compose.closed_star_derivative
#print axioms XuGap.Compose.star_slope
end XuGap
