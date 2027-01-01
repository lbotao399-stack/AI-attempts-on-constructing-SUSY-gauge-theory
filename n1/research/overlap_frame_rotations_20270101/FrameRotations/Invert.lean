import FrameRotations.Push
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! An eventual invertibility test in finite dimension, including dimension zero. A near-identity correction acts trivially on every convergent sequence in the limit. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {ρ : G →* Module.End ℂ V} {σ : G → Module.End ℂ W}
  {s : Finset K} {w : K → ℂ} {J : ℕ → V ≃ₗ[ℂ] W}

variable [FiniteDimensional ℂ W]

theorem determinant (f : ℕ → Module.End ℂ W)
    (p : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 x)) :
    Tendsto (fun i => LinearMap.det (f i)) atTop (𝓝 (1:ℂ)) := by
  let b := Module.finBasis ℂ W
  have t : Tendsto (fun i => LinearMap.toMatrix b b (f i)) atTop
      (𝓝 (LinearMap.toMatrix b b LinearMap.id)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    simp only [LinearMap.toMatrix_apply,LinearMap.id_apply,← Basis.coord_apply]
    exact ((b.coord j).continuous_of_finiteDimensional.tendsto _).comp (p (b k))
  have d : Continuous (fun A : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ =>
      A.det) := continuous_id.matrix_det
  have e := (d.tendsto _).comp t
  simpa only [Function.comp_def,LinearMap.toMatrix_id,Matrix.det_one,LinearMap.det_toMatrix] using e

theorem late (f : ℕ → Module.End ℂ W)
    (p : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 x)) :
    ∀ᶠ i in atTop, Bijective (f i) := by
  filter_upwards [(determinant f p).eventually_ne one_ne_zero] with i h
  exact (LinearMap.equivOfDetNeZero (f i) h).bijective

theorem varying (f : ℕ → Module.End ℂ W)
    (p : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 x)) {y : ℕ → W} {x : W}
    (u : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i => f i (y i)) atTop (𝓝 x) := by
  obtain ⟨d,b,c,_,t⟩ := coord (⊤ : Submodule ℂ W)
  have e (i) : f i (y i) = ∑ j, c j (y i) • f i (b j) := by
    conv_lhs => rw [t (y i) Submodule.mem_top]
    rw [map_sum]
    simp only [map_smul]
  conv_rhs => rw [t x Submodule.mem_top]
  simp only [e]
  exact tendsto_finset_sum _ fun j _ =>
    (((c j).continuous_of_finiteDimensional.tendsto x).comp u).smul (p (b j))

end FrameRotations

#print axioms FrameRotations.determinant
#print axioms FrameRotations.late
#print axioms FrameRotations.varying
