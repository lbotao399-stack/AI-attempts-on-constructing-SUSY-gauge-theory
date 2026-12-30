import JetComplex

/-!
# Real-linear maps preserve radial gauge and the source-free Maxwell system
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem post_diff (M : (Fin 3 → ℂ) →L[ℝ] V) {v : VectorField} (h : ContDiff ℝ ∞ v)
    (μ : Fin 4) : partialD μ (fun x => M (v x)) = fun x => M (partialD μ v x) := by
  funext x
  exact congrArg (fun L : R4 →L[ℝ] V => L (Pi.single μ 1))
    ((M.hasFDerivAt.comp x (h.differentiable (by simp) x).hasFDerivAt).fderiv)

theorem post_maxwell (M : (Fin 3 → ℂ) →L[ℝ] V) {A : Configuration}
    (h : solution true A) (ν : Fin 4) (x : R4) :
    ∑ μ, partialD μ (fun y => partialD μ (fun z => M (A ν z)) y -
      partialD ν (fun z => M (A μ z)) y) x = 0 := by
  have a : potential A := h.2
  have e (μ : Fin 4) :
      (fun y => partialD μ (fun z => M (A ν z)) y -
        partialD ν (fun z => M (A μ z)) y) = fun y => M (exteriorD A μ ν y) := by
    simp only [post_diff M (h.1 _),exteriorD,map_sub]
  simp only [e,post_diff M (smooth_exterior h.1 _ _),← map_sum,a.2 ν x,map_zero]

theorem post_radial (M : (Fin 3 → ℂ) →L[ℝ] V) {A : Configuration}
    (h : solution true A) (x : R4) : ∑ μ, x μ • M (A μ x) = 0 := by
  have a : potential A := h.2
  have e : ∑ μ, x μ • A μ x = 0 := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using a.1 x
  rw [← map_zero M,← e,map_sum]
  simp only [map_smul]

def projectColour (f : ℂ →L[ℝ] ℝ) : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun a => f.comp (ContinuousLinearMap.proj a)

def liftColour (f : ℂ →L[ℝ] ℝ) : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun a => (Complex.ofRealCLM.comp f).comp (ContinuousLinearMap.proj a)

def projected (f : ℂ →L[ℝ] ℝ) (A : Configuration) : Configuration :=
  fun μ x => liftColour f (A μ x)

theorem projected_sol (f : ℂ →L[ℝ] ℝ) {A : Configuration}
    (h : solution true A) : solution true (projected f A) := by
  refine ⟨fun μ => (liftColour f).contDiff.comp (h.1 μ), ?_⟩
  change potential (projected f A)
  refine ⟨fun x => ?_, post_maxwell (liftColour f) h⟩
  simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using post_radial (liftColour f) h x

#print axioms LinearJets.post_diff
#print axioms LinearJets.post_maxwell
#print axioms LinearJets.post_radial
#print axioms LinearJets.projectColour
#print axioms LinearJets.liftColour
#print axioms LinearJets.projected
#print axioms LinearJets.projected_sol
end LinearJets
