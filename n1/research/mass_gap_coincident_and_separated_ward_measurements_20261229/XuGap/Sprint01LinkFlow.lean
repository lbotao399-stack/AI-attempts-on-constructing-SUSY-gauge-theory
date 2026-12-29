import XuGap.Sprint01HaarTranslation

/-!
# Weighted derivative for the separated two-end link flow

The support condition and tangents refer to the actual gauge density
and overlap along the same path. The force is specified in weighted
units, so a zero of the collar never enters a denominator.
-/
noncomputable section
namespace XuGap.Sprint01.Source
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01

variable {r : XuGap.ActualU1FiniteRegulator} (a : Source r)

def weightedPair (m : ℝ) (U : r.gaugeConfig) :=
  (2 * (r.beta:ℂ)⁻¹ * (gaugeDensity r.beta U:ℂ)) * a.coeff U *
    fieldWord U m 2 ![OriginalMeasure.Occupied.unitRow a.w, OriginalMeasure.Occupied.unitRow a.i]

structure RegularAt (γ : ℝ → r.gaugeConfig) : Prop where
  support : ∀ᶠ t in 𝓝 (0:ℝ), gaugeDensity r.beta (γ t) ≠ 0
  db : ∀ i j, HasDerivAt (fun t => overlap (γ t) i j) (a.derivD (γ 0) i j) 0
  force : HasDerivAt (fun t => 2 * (r.beta:ℂ)⁻¹ * (gaugeDensity r.beta (γ t):ℂ))
    ((gaugeDensity r.beta (γ 0):ℂ) * a.force (γ 0)) 0
  probe : HasDerivAt (fun t => a.coeff (γ t)) 0 0

def AdmissibleAt (γ : ℝ → r.gaugeConfig) : Prop :=
  a.RegularAt γ ∨ (∀ᶠ t in 𝓝 (0:ℝ), gaugeDensity r.beta (γ t) = 0)

theorem weightedVariation (γ : ℝ → r.gaugeConfig) (h : a.AdmissibleAt γ) (m : ℝ) :
    HasDerivAt (fun t => a.weightedPair m (γ t)) (a.ordered m (γ 0)) 0 := by
  rcases h with h | h
  · have hp := linkPair r.geometry.even m (a.derivD (γ 0)) h.support h.db a.w a.i
    have hv := (h.force.mul h.probe).mul hp
    unfold weightedPair ordered orderedInsertion kernel weight
    convert hv using 1
    ring
  · have hz : a.ordered m (γ 0) = 0 := by
      simp [ordered, orderedInsertion, weight, h.self_of_nhds]
    rw [hz]
    apply (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [h] with t ht
    simp [weightedPair, ht]

def orbit (ν : Fin 4) (v : ℝ → SU2) (U : r.gaugeConfig) (t : ℝ) :=
  turn a.i.1 ν (v t) U

def moving (ν : Fin 4) (v : ℝ → SU2) (m t : ℝ) (U : r.gaugeConfig) :=
  a.weightedPair m (a.orbit ν v U t)

theorem movingDerivative (ν : Fin 4) (v : ℝ → SU2) (hv : v 0 = 1)
    (m : ℝ) (U : r.gaugeConfig) (h : a.AdmissibleAt (a.orbit ν v U)) :
    HasDerivAt (fun t => a.moving ν v m t U) (a.ordered m U) 0 := by
  have d := a.weightedVariation _ h m
  have ho : a.orbit ν v U 0 = U := by rw [orbit, hv, turnIdentity]
  rw [ho] at d
  exact d

theorem movingIntegral (ν : Fin 4) (v : ℝ → SU2) (m t : ℝ) :
    (∫ U, a.moving ν v m t U ∂linkMeasure r.geometry.n) =
      ∫ U, a.weightedPair m U ∂linkMeasure r.geometry.n :=
  turnIntegral _ _ _ _

end XuGap.Sprint01.Source
end

#print axioms XuGap.Sprint01.Source.weightedPair
#print axioms XuGap.Sprint01.Source.RegularAt
#print axioms XuGap.Sprint01.Source.AdmissibleAt
#print axioms XuGap.Sprint01.Source.weightedVariation
#print axioms XuGap.Sprint01.Source.orbit
#print axioms XuGap.Sprint01.Source.moving
#print axioms XuGap.Sprint01.Source.movingDerivative
#print axioms XuGap.Sprint01.Source.movingIntegral
