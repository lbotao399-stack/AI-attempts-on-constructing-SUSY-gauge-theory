import Step19MomentumComponents
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Paper
open Matrix Complex
open scoped InnerProductSpace
noncomputable section
set_option simprocs false

/-- Cyclicity of the literal field words implies density of their common
invariant domain. -/
theorem actual_domain_dense {T : QuantumTheory} (h : IsWightman T) :
    Dense (T.domain : Set T.H) := by
  apply h.cyclic.mono
  exact Submodule.span_le.mpr (by
    intro x hx
    obtain ⟨w,rfl⟩ := hx
    exact (T.word w ⟨T.vacuum,h.vacuum_mem⟩).property)

/-- Each literal momentum coordinate annihilates the actual invariant
vacuum. -/
theorem actual_momentum_vacuum {T : QuantumTheory} (h : IsWightman T)
    (μ : Fin 4) : T.momentum μ T.vacuum = 0 := by
  unfold QuantumTheory.momentum
  have e : (fun t : ℝ => T.poincare (t • EuclideanSpace.single μ 1) 1 T.vacuum) =
      fun _ : ℝ => T.vacuum := funext fun t => h.vacuum_invariant _ _
  rw [e,deriv_const,smul_zero]

/-- Every actual real directional generator is weakly symmetric on the
common dense domain. No self-adjointness or spectral theorem assumed. -/
theorem actual_directionalMomentum_symmetric {T : QuantumTheory} (h : IsWightman T)
    (b : Space) (ψ χ : T.domain) :
    ⟪T.directionalMomentum b ψ, (χ:T.H)⟫_ℂ =
      ⟪(ψ:T.H), T.directionalMomentum b χ⟫_ℂ := by
  let f : ℝ → T.H := fun t => T.poincare (t • b) 1 ψ
  let g : ℝ → T.H := fun t => T.poincare (t • b) 1 χ
  have hf : HasDerivAt f (deriv f 0) 0 :=
    (translation_hasDerivAt_sum h b ψ).differentiableAt.hasDerivAt
  have hg : HasDerivAt g (deriv g 0) 0 :=
    (translation_hasDerivAt_sum h b χ).differentiableAt.hasDerivAt
  have hi := HasDerivAt.inner ℂ hf hg
  have he : (fun t : ℝ => ⟪f t,g t⟫_ℂ) = fun _ : ℝ => ⟪(ψ:T.H),(χ:T.H)⟫_ℂ := by
    funext t
    exact (T.poincare (t • b) 1).inner_map_map ψ χ
  rw [he] at hi
  have hz := hi.unique (hasDerivAt_const (0:ℝ) ⟪(ψ:T.H),(χ:T.H)⟫_ℂ)
  have f0 : f 0 = ψ := by simp [f,h.poincare_one]
  have g0 : g 0 = χ := by simp [g,h.poincare_one]
  rw [f0,g0] at hz
  unfold QuantumTheory.directionalMomentum
  change ⟪-I • deriv f 0,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H), -I • deriv g 0⟫_ℂ
  rw [inner_smul_left,inner_smul_right]
  simp only [map_neg,Complex.conj_I,neg_neg]
  have k : ⟪deriv f 0,(χ:T.H)⟫_ℂ = -⟪(ψ:T.H),deriv g 0⟫_ℂ :=
    by linear_combination hz
  rw [k]
  ring

end
end Paper
#print axioms Paper.actual_domain_dense
#print axioms Paper.actual_momentum_vacuum
#print axioms Paper.actual_directionalMomentum_symmetric
