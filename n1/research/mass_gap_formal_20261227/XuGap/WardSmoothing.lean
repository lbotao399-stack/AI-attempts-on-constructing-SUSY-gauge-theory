import XuGap.WardDetectors

/-!
# Pointwise smoothing suffices on a finite-dimensional test family
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {V W E Y D : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {α ι : Type} {l : Filter α}

theorem finite_observation_limit [FiniteDimensional ℂ W] [FiniteDimensional ℂ D]
    {a : W →L[ℂ] D} {b : α → W →L[ℂ] D}
    (h : ∀ y, Tendsto (fun r => b r y) l (𝓝 (a y))) :
    Tendsto b l (𝓝 a) := by
  let B := Module.finBasis ℂ W
  let eval : (W →L[ℂ] D) →ₗ[ℂ] (Fin (Module.finrank ℂ W) → D) :=
    { toFun := fun A j => A (B j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective eval := by
    intro u v he
    have hh : u.toLinearMap = v.toLinearMap :=
      B.ext (fun j => congrFun he j)
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun hh x
  obtain ⟨s,hs⟩ := eval.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have e : ∀ A, s (eval A) = A := fun A => LinearMap.congr_fun hs A
  have k : Tendsto (fun r => eval (b r)) l (𝓝 (eval a)) :=
    tendsto_pi_nhds.mpr fun j => h (B j)
  have f := (s.continuous_of_finiteDimensional.tendsto _).comp k
  simpa only [Function.comp_def,e] using f

theorem fixed_witness_limit [FiniteDimensional ℂ W]
    {a : ι → W →L[ℂ] ℂ} {b : α → ι → W →L[ℂ] ℂ}
    (g : ∀ w, (∀ j, a j w = 0) → w = 0)
    (h : ∀ y j, Tendsto (fun r => b r j y) l (𝓝 (a j y))) :
    ∃ s : Finset ι, Function.Injective (witnessRead a s) ∧
      Tendsto (fun r => witnessRead (b r) s) l (𝓝 (witnessRead a s)) := by
  obtain ⟨s,k⟩ := finite_witnesses a g
  refine ⟨s,k,finite_observation_limit ?_⟩
  intro y
  exact tendsto_pi_nhds.mpr fun j => h y j

#print axioms XuGap.finite_observation_limit
#print axioms XuGap.fixed_witness_limit
end XuGap
