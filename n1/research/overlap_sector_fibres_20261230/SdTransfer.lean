import SdScalars
import SdActs

/-!
# The multiplicity-one representation on the standard factor
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum TopologicalSpace
namespace StandardSpectrum
variable {T : Theory}

theorem transfer : TransferClaim := by
  intro T X Y t c m b n S g μ ν π l h U u
  haveI := h.2.1
  obtain ⟨k,_,W,e,_⟩ := l
  let G : S →ₗ[ℂ] C(X,ℂ) :=
    { toFun := g
      map_add' := g.map_add'
      map_smul' := g.map_smul' }
  let z : S →ₗ[ℂ] Lp ℂ 2 ν := W.symm.toLinearEquiv.toLinearMap.comp
    ((ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp G)
  have d (B : S) : z B ∘ π =ᵐ[μ] g B := by
    have j := e (z B)
    change W (W.symm (ContinuousMap.toLp 2 μ ℂ (g B))) =ᵐ[μ] _ at j
    rw [W.apply_symm_apply] at j
    exact j.symm.trans ((g B).coeFn_toLp μ)
  refine ⟨z,⟨lift_laws k h d,factor_action k u d⟩,?_⟩
  intro y v
  exact LinearMap.ext fun B => pull_unique k _ _ (((v.1).1 B).trans (d B).symm)

#print axioms StandardSpectrum.transfer
end StandardSpectrum
