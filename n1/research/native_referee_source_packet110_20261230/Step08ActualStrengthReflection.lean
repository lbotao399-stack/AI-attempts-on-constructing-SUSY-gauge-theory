import Step08ActualBilinearReflectionSplit
import Step08ActualFineFaceReadReflection
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

/-- Actual generator transforms with the spin matrix at the reflected site;
the adjoint colour index is unchanged in the linear coordinate operation. -/
theorem actual_reflection_gluino_generator (cut : Lattice N) (μ : Fin 4)
    (x : Lattice N) (α : Fin 4) (a : Fin 3) :
    subst (reflectionSourceFrame cut μ) (gluino (x,α,a))=
      ∑ β, reflectionSpin μ α β • gluino (reflectSite cut μ x,β,a) := by
  rw [← siteSpinInsert_gen x a α,subst_comp,siteSpinInsert_frame,← subst_comp,subst_gen,map_sum]
  simp only [map_smul,siteSpinInsert_gen]

def reflectedStrengthField (μ ρ σ α : Fin 4) (U : GaugeField (N*2))
    (x : Lattice N) : Grassmann N :=
  ∑ a, reflectedStencilRead μ ρ σ U x a • gluino (x,α,a)

/-- Full actual F λ source transformation to the backward transported
signed stencil; the finite forward stencil is NOT silently substituted. -/
theorem actual_latticeField_strength_reflection (cut : Lattice N) (μ ρ σ α : Fin 4)
    (h : ρ≠σ) (U : GaugeField (N*2)) (x : Lattice N) :
    subst (reflectionSourceFrame cut μ)
      (latticeField x (doubledReflectGauge cut μ U) (.strength ρ σ α))=
      (if ρ=μ ∨ σ=μ then (-1:ℂ) else 1) •
        (∑ β, reflectionSpin μ α β • reflectedStrengthField μ ρ σ β U (reflectSite cut μ x)) := by
  let s : ℂ := if ρ=μ ∨ σ=μ then -1 else 1
  have hf (a : Fin 3) : fieldStrength (doubledReflectGauge cut μ U) x ρ σ a =
      s*reflectedStencilRead μ ρ σ U (reflectSite cut μ x) a := by
    rw [actual_fieldStrength_reflected_stencil cut μ ρ σ h U x a]
    by_cases hh : ρ=μ ∨ σ=μ <;> simp [s,hh]
  change subst (reflectionSourceFrame cut μ)
    (∑ a, fieldStrength (doubledReflectGauge cut μ U) x ρ σ a • gluino (x,α,a)) =
    s • (∑ β, reflectionSpin μ α β • reflectedStrengthField μ ρ σ β U (reflectSite cut μ x))
  simp only [map_sum,map_smul,hf,actual_reflection_gluino_generator,reflectedStrengthField,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β hβ
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  ring

#print axioms actual_reflection_gluino_generator
#print axioms actual_latticeField_strength_reflection
end
end Paper
