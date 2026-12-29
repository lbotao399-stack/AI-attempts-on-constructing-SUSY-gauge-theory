import XuGap.CompletePartition
import XuGap.RetainedContinuity
import XuGap.RetainedEvents

/-!
# A single normalization for the entire vector

The only denominator in the densities is the *integrated* vacuum
at the same fine mass. It stays positive at zero mass as well.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)
    (l j : List (Line r.geometry.n))

def chargeWeight (U : r.gaugeConfig) := gaugeDensity r.beta U / normalizer r m

def positiveRead (a : List (Line r.geometry.n)) (U : r.gaugeConfig) :=
  chargeWeight r m U * complete U m (chargeBasis r.geometry.n) l a

theorem positive_linear (a : List (Line r.geometry.n)) (U : r.gaugeConfig) :
    (positiveRead r m l a U : ℂ) =
      (chargeWeight r m U : ℂ) * inserted U m (insertions 1 l (pairedBra a)) := by
  rw [positiveRead,Complex.ofReal_mul]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [chargeWeight,h]
  rw [complete_linear _ _ _ r.geometry.even h]

theorem charge_continuous (W : r.gaugeConfig → Ket r.slots)
    (hw : ∀ a, Continuous (fun U => (gaugeDensity r.beta U : ℂ) * W U a)) (a : Bra r.slots) :
    Continuous (fun U => (chargeWeight r m U : ℂ) * W U a) := by
  simp only [chargeWeight,Complex.ofReal_div,div_mul_eq_mul_div]
  exact (hw a).div_const _

theorem positive_continuous (a : List (Line r.geometry.n)) :
    Continuous (positiveRead r m l a) := by
  have h : Continuous (fun U => (positiveRead r m l a U : ℂ)) := by
    simp only [positive_linear]
    exact charge_continuous r m (fun U => inserted U m) (fixed_inserted r m) _
  exact Complex.continuous_re.comp h

theorem positive_integrable (a : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    IntegrableOn (positiveRead r m l a) S (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact ((positive_continuous r m l a).integrable_of_hasCompactSupport
    (μ := linkMeasure r.geometry.n) (HasCompactSupport.of_compactSpace _)).integrableOn

theorem charge_support (U : r.gaugeConfig) (h : chargeWeight r m U ≠ 0) :
    gaugeDensity r.beta U ≠ 0 := by
  intro t
  simp [chargeWeight,t] at h

variable {m} (h : 0 ≤ m) (h' : m ≤ 1)
include h h'

theorem charge_sign (U : r.gaugeConfig) : 0 ≤ chargeWeight r m U :=
  div_nonneg (density_nonneg _ _) (normalizer_positive r h h').le

theorem positive_sign (a : List (Line r.geometry.n)) (U : r.gaugeConfig) :
    0 ≤ positiveRead r m l a U := by
  by_cases t : chargeWeight r m U = 0
  · rw [positiveRead,t,zero_mul]
  exact mul_nonneg (charge_sign r h h' _)
    (complete_nonneg _ _ _ r.geometry.even (charge_support r m U t) h)

#print axioms XuGap.OriginalMeasure.Occupied.Mass.chargeWeight
#print axioms XuGap.OriginalMeasure.Occupied.Mass.positiveRead
#print axioms XuGap.OriginalMeasure.Occupied.Mass.positive_linear
#print axioms XuGap.OriginalMeasure.Occupied.Mass.charge_continuous
#print axioms XuGap.OriginalMeasure.Occupied.Mass.positive_continuous
#print axioms XuGap.OriginalMeasure.Occupied.Mass.positive_integrable
#print axioms XuGap.OriginalMeasure.Occupied.Mass.charge_support
#print axioms XuGap.OriginalMeasure.Occupied.Mass.charge_sign
#print axioms XuGap.OriginalMeasure.Occupied.Mass.positive_sign

end XuGap.OriginalMeasure.Occupied.Mass
