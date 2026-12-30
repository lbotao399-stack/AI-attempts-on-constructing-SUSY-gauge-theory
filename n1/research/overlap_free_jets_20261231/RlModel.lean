import RlPost

/-!
# Real projections of complex solutions are native smooth free fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

def realModel {m : ℕ} (f : ℂ →L[ℝ] ℝ) {A : Configuration} {ψ : Fin m → Configuration}
    (h : solution true A) (g : ∀ i, solution false (ψ i)) : Smooth where
  A μ x := projectColour f (A μ x)
  A_smooth μ := (projectColour f).contDiff.comp (h.1 μ)
  size := m
  ψ := ψ
  ψ_smooth i := (g i).1

theorem real_free {m : ℕ} (f : ℂ →L[ℝ] ℝ) {A : Configuration} {ψ : Fin m → Configuration}
    (h : solution true A) (g : ∀ i, solution false (ψ i)) : (realModel f h g).Free := by
  refine ⟨?_,post_maxwell (projectColour f) h,fun i => ?_⟩
  · intro x a
    have e := congrFun (post_radial (projectColour f) h x) a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
    exact e
  · have d : spinSolution (ψ i) := (g i).2
    exact d

theorem projected_value {m : ℕ} (f : ℂ →L[ℝ] ℝ) {A : Configuration}
    {ψ : Fin m → Configuration} (h : solution true A) (g : ∀ i, solution false (ψ i)) :
    complexValue (projected f A) ψ = linValue (realModel f h g) := by
  apply FreeAlgebra.hom_ext
  funext p
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩ <;> rfl

theorem real_axis (t : ℝ) (A : Configuration) :
    projected Complex.reCLM A + (t : ℂ) • projected Complex.imCLM A =
    projected (Complex.reCLM + t • Complex.imCLM) A := by
  funext μ x a
  change ((A μ x a).re : ℂ) + (t : ℂ) * ((A μ x a).im : ℂ) =
    (((A μ x a).re + t * (A μ x a).im : ℝ) : ℂ)
  simp only [Complex.ofReal_add,Complex.ofReal_mul]

theorem complex_axis (A : Configuration) :
    projected Complex.reCLM A + Complex.I • projected Complex.imCLM A = A := by
  funext μ x a
  change ((A μ x a).re : ℂ) + Complex.I * ((A μ x a).im : ℂ) = A μ x a
  rw [mul_comm,Complex.re_add_im]

#print axioms LinearJets.realModel
#print axioms LinearJets.real_free
#print axioms LinearJets.projected_value
#print axioms LinearJets.real_axis
#print axioms LinearJets.complex_axis
end LinearJets
