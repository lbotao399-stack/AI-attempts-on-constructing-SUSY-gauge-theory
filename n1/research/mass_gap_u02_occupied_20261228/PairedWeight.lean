import XuGap.FixedReading

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Positive finite measures for the actual paired insertions

The empty insertion has the original probability density. The
sum over a complete paired basis removes the fermion factor
but keeps the same global partition function.
-/

open MeasureTheory

theorem assign_scale {J : Type} (l : List J) (F : List J → List J → ℝ) (x : ℝ) :
    assign l (fun a b => x * F a b) = x * assign l F := by
  induction l generalizing F with
  | nil => rfl
  | cons j l ih =>
    rw [assign_cons,assign_cons,mul_add]
    exact congrArg₂ (· + ·) (ih (fun a b => F (j::a) b)) (ih (fun a b => F a (j::b)))

variable (r : XuGap.ActualU1FiniteRegulator)

theorem pair_continuous (a : List (Line r.geometry.n)) : Continuous (pairWeight r a) := by
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.comp (pair_sum r a).continuous

theorem pair_nonneg (a : List (Line r.geometry.n)) (U : r.gaugeConfig) : 0 ≤ pairWeight r a U := by
  by_cases h : gaugeDensity r.beta U = 0
  · simp [pairWeight,h]
  exact mul_nonneg (div_nonneg (density_nonneg _ _) (partition_pos r).le)
    (paired_nonnegative r.geometry.even h _)

theorem pair_empty : pairWeight r [] = normalizedWeight r := by
  funext U
  rw [pairWeight,empty_paired,normalizedWeight,weight]
  ring

theorem pair_total (U : r.gaugeConfig) :
    pairingTotal (fun a => pairWeight r a U) (chargeBasis r.geometry.n) =
      gaugeDensity r.beta U / partition r := by
  have h := assign_scale (chargeBasis r.geometry.n) (fun a _ => pairedValue U a)
    (gaugeDensity r.beta U / partition r)
  change _ = _ * pairingTotal (pairedValue U) (chargeBasis r.geometry.n) at h
  rwa [charge_sum U r.geometry.even,mul_one] at h

theorem pair_integrable (a : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    IntegrableOn (pairWeight r a) S (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact ((pair_continuous r a).integrable_of_hasCompactSupport
    (μ := linkMeasure r.geometry.n) (HasCompactSupport.of_compactSpace _)).integrableOn

def pairIntegral (S : Set r.gaugeConfig) (a : List (Line r.geometry.n)) : ℝ :=
  ∫ U in S, pairWeight r a U ∂linkMeasure r.geometry.n

theorem pair_positive (S : Set r.gaugeConfig) (a : List (Line r.geometry.n)) :
    0 ≤ pairIntegral r S a := integral_nonneg (pair_nonneg r a)

theorem pair_normalized : pairIntegral r Set.univ [] = 1 := by
  rw [pairIntegral,pair_empty,Measure.restrict_univ,normalized_integral]

#print axioms XuGap.OriginalMeasure.Occupied.assign_scale
#print axioms XuGap.OriginalMeasure.Occupied.pair_continuous
#print axioms XuGap.OriginalMeasure.Occupied.pair_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.pair_empty
#print axioms XuGap.OriginalMeasure.Occupied.pair_total
#print axioms XuGap.OriginalMeasure.Occupied.pair_integrable
#print axioms XuGap.OriginalMeasure.Occupied.pair_positive
#print axioms XuGap.OriginalMeasure.Occupied.pair_normalized

end XuGap.OriginalMeasure.Occupied
