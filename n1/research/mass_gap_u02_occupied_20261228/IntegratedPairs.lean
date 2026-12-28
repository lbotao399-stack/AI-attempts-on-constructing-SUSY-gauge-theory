import XuGap.CoveredPairs

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Pair correlation on the original link integral

Each product uses a single copy of the gauge density. Repeated
occurrences are included in every binary assignment.
-/

open MeasureTheory

theorem integral_assign {J T : Type} [MeasurableSpace T] (μ : Measure T)
    (l : List J) (F : List J → List J → T → ℝ) (h : ∀ a b, Integrable (F a b) μ) :
    Integrable (fun U => assign l (fun a b => F a b U)) μ ∧
    (∫ U, assign l (fun a b => F a b U) ∂μ) =
      assign l (fun a b => ∫ U, F a b U ∂μ) := by
  induction l generalizing F with
  | nil => exact ⟨h [] [],rfl⟩
  | cons j l ih =>
    obtain ⟨u,p⟩ := ih (fun a b => F (j::a) b) (fun a b => h _ _)
    obtain ⟨v,q⟩ := ih (fun a b => F a (j::b)) (fun a b => h _ _)
    simp only [assign_cons]
    exact ⟨u.add v,(integral_add u v).trans (congrArg₂ (· + ·) p q)⟩

variable (r : XuGap.ActualU1FiniteRegulator) (S : Set r.gaugeConfig)

theorem integrated_total :
    pairingTotal (pairIntegral r S) (chargeBasis r.geometry.n) =
      ∫ U in S, gaugeDensity r.beta U / partition r ∂linkMeasure r.geometry.n := by
  have t := (integral_assign ((linkMeasure r.geometry.n).restrict S) (chargeBasis r.geometry.n)
    (fun a _ => pairWeight r a) (fun a _ => pair_integrable r a S)).2
  simp only [← pair_total r]
  exact t.symm

def pairCorrelation (a b : List (Line r.geometry.n)) : ℝ :=
  ∫ U in S, pairWeight r a U * pairedValue U b ∂linkMeasure r.geometry.n

theorem product_nonneg (a b : List (Line r.geometry.n)) (U : r.gaugeConfig) :
    0 ≤ pairWeight r a U * pairedValue U b := by
  by_cases h : gaugeDensity r.beta U = 0
  · simp [pairWeight,h]
  exact mul_nonneg (pair_nonneg r a U) (paired_nonnegative r.geometry.even h _)

theorem correlation_nonneg (a b : List (Line r.geometry.n)) :
    0 ≤ pairCorrelation r S a b := integral_nonneg (product_nonneg r a b)

theorem product_integrable (a b : List (Line r.geometry.n)) :
    IntegrableOn (fun U => pairWeight r a U * pairedValue U b) S (linkMeasure r.geometry.n) := by
  simpa only [Function.comp_def,Complex.ofReal_re] using
    ((pair_product_sum r a b).integrable S).re

#print axioms XuGap.OriginalMeasure.Occupied.integral_assign
#print axioms XuGap.OriginalMeasure.Occupied.integrated_total
#print axioms XuGap.OriginalMeasure.Occupied.product_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.correlation_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.product_integrable

end XuGap.OriginalMeasure.Occupied
