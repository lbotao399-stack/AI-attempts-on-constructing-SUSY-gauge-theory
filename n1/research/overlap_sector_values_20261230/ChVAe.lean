import ChVFibers
import VaEnd

/-!
# A single exceptional set suffices for every noncoincident configuration
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

variable {n : ℕ} {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}

theorem simultaneous {F : Λ → (Fin n → E4) → ℂ} {f : Λ → ℂ}
    (reg : ∀ᵐ t ∂μ, ContinuousOn (F t) {x | Function.Injective x})
    (eq : ∀ x : Fin n → E4, Function.Injective x → ∀ᵐ t ∂μ, F t x = f t) :
    ∀ᵐ t ∂μ, ∀ x : Fin n → E4, Function.Injective x → F t x = f t := by
  let X := {x : Fin n → E4 | Function.Injective x}
  obtain ⟨d,a,b⟩ := TopologicalSpace.exists_countable_dense X
  letI : Countable d := a.to_subtype
  have k : ∀ᵐ t ∂μ, ∀ i : d, F t (i.1 : Fin n → E4) = f t :=
    ae_all_iff.mpr fun i => eq _ i.1.2
  filter_upwards [reg,k] with t h m
  intro x hx
  have c : Continuous (fun y : X => F t y) := continuousOn_iff_continuous_restrict.mp h
  have e : (fun y : X => F t y) = fun _ => f t :=
    Continuous.ext_on b c continuous_const (fun i hi => m ⟨i,hi⟩)
  exact congrFun e ⟨x,hx⟩

theorem fiber_eq {F : Λ → (Fin n → E4) → ℂ} {f : Λ → ℂ}
    (reg : ∀ᵐ t ∂μ, ContinuousOn (F t) {x | Function.Injective x})
    (b : ∀ x : Fin n → E4, Function.Injective x → Integrable (fun t => F t x) μ)
    (g : Integrable f μ)
    (e : ∀ A, MeasurableSet A → ∀ x : Fin n → E4, Function.Injective x →
      ∫ t in A, F t x ∂μ = ∫ t in A, f t ∂μ) :
    ∀ᵐ t ∂μ, ∀ x : Fin n → E4, Function.Injective x → F t x = f t := by
  refine simultaneous reg (fun x hx => ?_)
  exact Integrable.ae_eq_of_forall_setIntegral_eq _ _ (b x hx) g (fun A hA _ => e A hA x hx)

#print axioms ChiralValues.simultaneous
#print axioms ChiralValues.fiber_eq
end ChiralValues
