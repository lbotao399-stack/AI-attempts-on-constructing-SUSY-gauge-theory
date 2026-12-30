import JetRanges
import PrbCentral

/-!
# The free spinor symbol is detected by smooth complex solutions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

def complexLetter {m : ℕ} (A : Configuration) (ψ : Fin m → Configuration) :
    Factor → Smooth.Grassmann m
  | (.curv ds ρ σ,a) => algebraMap ℂ _ (jet A true (.curv ds ρ σ,a))
  | (.gluino ds α,a) => ExteriorAlgebra.ι ℂ fun i => jet (ψ i) false (.gluino ds α,a)

def complexValue {m : ℕ} (A : Configuration) (ψ : Fin m → Configuration) :
    Raw →ₐ[ℂ] Smooth.Grassmann m :=
  FreeAlgebra.lift ℂ (complexLetter A ψ)

def complexNull (P : Raw) : Prop :=
  ∀ (m : ℕ) (A : Configuration) (ψ : Fin m → Configuration),
    solution true A → (∀ i, solution false (ψ i)) → complexValue A ψ P = 0

theorem realized_value (P : Raw) (m : ℕ) (f : Module.Dual ℂ Lett)
    (g : Lett →ₗ[ℂ] Fin m → ℂ) :
    ∃ (A : Configuration) (ψ : Fin m → Configuration),
      solution true A ∧ (∀ i, solution false (ψ i)) ∧
      complexValue A ψ P = superRead f g (symbol P) := by
  obtain ⟨s,b⟩ := support P
  obtain ⟨A,ha,a⟩ := realize true s f
  choose ψ hψ e using fun i : Fin m =>
    realize false s ((LinearMap.proj i).comp g)
  refine ⟨A,ψ,ha,hψ,b m _ ((superRead f g).comp symbol) ?_⟩
  intro p hp
  simp only [complexValue,symbol,AlgHom.comp_apply,FreeAlgebra.lift_ι_apply]
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · simp only [complexLetter,a _ hp,packet,↓reduceIte,onFactor,superRead,lift_ev,
      LinearMap.comp_apply,Algebra.linearMap_apply]
  · simp only [complexLetter,fun i => e i _ hp,packet,Bool.false_eq_true,↓reduceIte,
      onFactor,superRead,lift_od,LinearMap.comp_apply,LinearMap.proj_apply]

theorem symbol_zero {P : Raw} (h : complexNull P) : symbol P = 0 := by
  refine super_separate _ fun m f g => ?_
  obtain ⟨A,ψ,a,b,e⟩ := realized_value P m f g
  rw [← e,h m A ψ a b]

#print axioms LinearJets.complexLetter
#print axioms LinearJets.complexValue
#print axioms LinearJets.complexNull
#print axioms LinearJets.realized_value
#print axioms LinearJets.symbol_zero
end LinearJets
