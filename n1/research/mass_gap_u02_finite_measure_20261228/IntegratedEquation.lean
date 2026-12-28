import XuGap.SeparatedEquation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Exact finite recurrence for every ordered list of physical bare gluinos
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator) {k : ℕ}
  (f : Fin k → r.slots → ℂ) (u g : r.slots → ℂ)

def gluinos : XuGap.ActualU1FiniteSourceRequest r :=
  ⟨k, fun _ j => r.physicalFieldRow (f j)⟩

def gluinoPair (v : r.slots → ℂ) (g : r.slots → ℂ) : ℂ :=
  (r.spacing:ℂ)^4 * ((g ᵥ* (-charge)) ⬝ᵥ v)

theorem gluino_integrable :
    Integrable (sourceDensity r (gluinos r f)) (linkMeasure r.geometry.n) :=
  weighted_source_integral _ _ continuous_const

theorem replace_gluino (j : Fin k) :
    replaceSource r (gluinos r f) (fun _ => r.physicalFieldRow u) j =
      gluinos r (Function.update f j u) := by
  unfold replaceSource gluinos
  congr 1
  funext U i
  by_cases h : i = j
  · subst i; simp
  · simp [h]

theorem all_gluino_contacts :
    XuGap.actualU1SourceFunctional r (insertEquation r (gluinos r f)
        (fun _ => r.physicalFieldRow u) (fun _ => g)) =
      gluinoPair r u g * XuGap.actualU1SourceFunctional r (gluinos r f) -
      ∑ j, gluinoPair r (f j) g *
        XuGap.actualU1SourceFunctional r (gluinos r (Function.update f j u)) := by
  let T := fun j : Fin k => fun U : r.gaugeConfig =>
    gluinoPair r (f j) g * sourceDensity r (gluinos r (Function.update f j u)) U
  have hi (j : Fin k) (_ : j ∈ univ) : Integrable (T j) (linkMeasure r.geometry.n) :=
    (gluino_integrable r _).const_mul _
  rw [source_contact_integral]
  have h (j : Fin k) (U : r.gaugeConfig) :
      (eqDual r g ⬝ᵥ (gluinos r f).rows U j) *
        sourceDensity r (replaceSource r (gluinos r f) (fun _ => r.physicalFieldRow u) j) U =
        T j U := by
    rw [replace_gluino]
    change (eqDual r g ⬝ᵥ r.physicalFieldRow (f j)) * _ = _
    rw [contact_volume]
    rfl
  simp_rw [h,contact_volume]
  erw [integral_sub ((gluino_integrable r f).const_mul (gluinoPair r u g)) (integrable_finset_sum univ hi),
    integral_const_mul,integral_finset_sum univ hi]
  simp only [T,integral_const_mul,source_integral,gluinoPair]

#print axioms XuGap.OriginalMeasure.gluino_integrable
#print axioms XuGap.OriginalMeasure.replace_gluino
#print axioms XuGap.OriginalMeasure.all_gluino_contacts

end XuGap.OriginalMeasure
