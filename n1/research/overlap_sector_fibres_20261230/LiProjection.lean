import LiClaim

/-!
# The scalar vacuum limit controls the norm for orthogonal projections
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

variable {ι : Type} {F : Filter ι} {P : ι → T.H →L[ℂ] T.H}

theorem square (p : ∀ i, (P i).adjoint = P i ∧ P i * P i = P i) (i : ι) (v : T.H) :
    ‖⟪v,P i v⟫_ℂ‖ = ‖P i v‖ ^ 2 := by
  have e : ⟪P i v,P i v⟫_ℂ = ⟪v,P i v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,(p i).1,← ContinuousLinearMap.mul_apply,
      (p i).2]
  rw [← e,inner_self_eq_norm_sq_to_K]
  simp

theorem contraction (p : ∀ i, (P i).adjoint = P i ∧ P i * P i = P i) (i : ι) (v : T.H) :
    ‖P i v‖ ≤ ‖v‖ := by
  by_cases e : P i v = 0
  · rw [e,norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr e)
  rw [← pow_two,← square p i v]
  exact norm_inner_le_norm _ _

theorem vector_limit (p : ∀ i, (P i).adjoint = P i ∧ P i * P i = P i) {v : T.H}
    (h : Tendsto (fun i => ⟪v,P i v⟫_ℂ) F (𝓝 0)) : Tendsto (fun i => P i v) F (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have k := h.norm.sqrt
  simp_rw [square p,Real.sqrt_sq (norm_nonneg _),norm_zero,Real.sqrt_zero] at k
  exact k

#print axioms SectorLInfinity.square
#print axioms SectorLInfinity.contraction
#print axioms SectorLInfinity.vector_limit
end SectorLInfinity
