import XuGap.IntegratedPairs

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Square on every restricted original Haar integral

The correlations on the right use the same links for both
factors. There is no assumption of factorization.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

def singletonSum (l : List (Line r.geometry.n)) (U : r.gaugeConfig) :=
  choiceSum l (fun s => Complex.normSq
    (fockForm (reference r.geometry.n) (actWord (slotX r.geometry.n) s (original U))))

theorem square_weight (l : List (Line r.geometry.n)) (U : r.gaugeConfig) :
    gaugeDensity r.beta U / partition r * singletonSum r l U =
      assign l (fun a b => pairWeight r a U * pairedValue U b) := by
  have t := assign_scale l (fun a b => pairedValue U a * pairedValue U b)
    (gaugeDensity r.beta U / partition r)
  simp only [pairWeight,mul_assoc]
  rw [t]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h]
  rw [singletonSum,(physical_square r.geometry.even h).2.2 l]

theorem integrated_square (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    IntegrableOn (fun U => gaugeDensity r.beta U / partition r * singletonSum r l U)
      S (linkMeasure r.geometry.n) ∧
    (∫ U in S, gaugeDensity r.beta U / partition r * singletonSum r l U ∂linkMeasure r.geometry.n) =
      assign l (pairCorrelation r S) := by
  simp only [square_weight]
  exact integral_assign _ l (fun a b U => pairWeight r a U * pairedValue U b)
    (product_integrable r S)

theorem correlation_flags (a b : List (Line r.geometry.n))
    {ι : Type} [Fintype ι] [DecidableEq ι] (flags : ι → Set r.gaugeConfig)
    (hm : ∀ i, MeasurableSet (flags i)) :
    pairCorrelation r Set.univ a b =
      ∑ k ∈ range (slotCount r.geometry.n + 1), ∑ j ∈ Icc (-(k:ℤ)) k, ∑ p : ι → Bool,
        pairCorrelation r (indexSector r k j ∩ patternSet r flags p) a b := by
  apply Complex.ofReal_injective
  simpa only [pairCorrelation,integral_complex_ofReal,Complex.ofReal_sum] using
    (pair_product_sum r a b).flags flags hm

#print axioms XuGap.OriginalMeasure.Occupied.square_weight
#print axioms XuGap.OriginalMeasure.Occupied.integrated_square
#print axioms XuGap.OriginalMeasure.Occupied.correlation_flags

end XuGap.OriginalMeasure.Occupied
