import XuGap.SourceInsertion
import XuGap.VacuumSupport

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Integrable original source requests and physical insertions

Representatives are used for continuity across the zero-weight collar only.
Neither the rows on the admitted set nor the denominator are changed.
-/

open MeasureTheory XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01

variable (r : XuGap.ActualU1FiniteRegulator)

def Covered {Y : Type} [TopologicalSpace Y] (f : r.gaugeConfig → Y) :=
  ∃ F : r.gaugeConfig → Y, Continuous F ∧
    ∀ U, gaugeDensity r.beta U ≠ 0 → f U = F U

def InDomain (q : XuGap.ActualU1FiniteSourceRequest r) :=
  ∀ j, Covered r (fun U => q.rows U j)

theorem continuous_covered {Y : Type} [TopologicalSpace Y] {f : r.gaugeConfig → Y}
    (hf : Continuous f) : Covered r f := ⟨f,hf,fun _ _ => rfl⟩

theorem full_covered (q : XuGap.ActualU1FiniteSourceRequest r) (h : InDomain r q) :
    Covered r q.rows := by
  choose f hf he using h
  exact ⟨fun U j => f j U,continuous_pi hf,fun U ha => funext fun j => he j U ha⟩

theorem covered_continuous (q : XuGap.ActualU1FiniteSourceRequest r) (h : InDomain r q) :
    Continuous (sourceDensity r q) := by
  obtain ⟨F,hF,e⟩ := full_covered r q h
  have t : sourceDensity r q = (fun U => (gaugeDensity r.beta U:ℂ) *
      fieldWord U masslessTuning q.degree (F U) / XuGap.actualU1VacuumDenominator r) := by
    funext U
    by_cases ha : gaugeDensity r.beta U = 0
    · simp [sourceDensity,ha]
    rw [sourceDensity,e U ha]
  rw [t]
  exact (actual_weighted_word_continuous r.beta _ _ F hF
    (fun U ha => actual_slack_admitted r.beta U ha)).div_const _

theorem covered_integrable (q : XuGap.ActualU1FiniteSourceRequest r) (h : InDomain r q) :
    Integrable (sourceDensity r q) (linkMeasure r.geometry.n) :=
  (XuGap.actualU1_numerator_integrable_of_row_representatives r q h).div_const _

variable (u g : r.gaugeConfig → r.slots → ℂ)

theorem covered_equation (h : Covered r g) :
    Covered r (fun U => r.physicalEquationRow U (g U)) := by
  obtain ⟨F,hF,t⟩ := h
  refine ⟨fun U => XuGap.actualEquationExtension r U (F U),?_,?_⟩
  · apply continuous_pi
    intro i
    unfold XuGap.actualEquationExtension
    apply continuous_const.mul
    apply continuous_finset_sum
    intro j _
    have hM : Continuous (fun U:r.gaugeConfig =>
        (((1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))):Op r.geometry.n)) :=
      continuous_const.smul (continuous_const.add (continuous_const.mul
        (polarityExtension_continuous.comp wilsonH_continuous)))
    exact ((continuous_apply j).comp hF).mul
      ((continuous_apply i).comp ((continuous_apply j).comp hM))
  · intro U ha
    dsimp only
    rw [t U ha,XuGap.actualEquationExtension_eq r U _ ha]

theorem covered_update (q : XuGap.ActualU1FiniteSourceRequest r) (h : InDomain r q)
    (hu : Covered r u) (j : Fin q.degree) :
    InDomain r (replaceSource r q u j) := by
  change ∀ i : Fin q.degree, Covered r (fun U => Function.update (q.rows U) j (u U) i)
  intro i
  by_cases e : i = j
  · subst i; simpa only [Function.update_self] using hu
  · simp only [Function.update_of_ne e]; exact h i

theorem covered_insert (q : XuGap.ActualU1FiniteSourceRequest r) (h : InDomain r q)
    (hu : Covered r u) (hg : Covered r g) :
    InDomain r (insertEquation r q u g) := by
  change ∀ i : Fin (q.degree+2), Covered r (fun U =>
    extendTest (q.rows U) (u U) (r.physicalEquationRow U (g U)) i)
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp only [extendTest,Fin.addCases_left]; exact h j
  · intro j
    simp only [extendTest,Fin.addCases_right]
    fin_cases j
    · exact hu
    · exact covered_equation r g hg

#print axioms XuGap.OriginalMeasure.continuous_covered
#print axioms XuGap.OriginalMeasure.full_covered
#print axioms XuGap.OriginalMeasure.covered_continuous
#print axioms XuGap.OriginalMeasure.covered_integrable
#print axioms XuGap.OriginalMeasure.covered_equation
#print axioms XuGap.OriginalMeasure.covered_update
#print axioms XuGap.OriginalMeasure.covered_insert

end XuGap.OriginalMeasure
