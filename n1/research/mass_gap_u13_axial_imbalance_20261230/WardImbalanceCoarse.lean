import XuGap.WardImbalanceTracking

/-!
# An explicit one-quarter budget for misses, false alarms and transfer
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

variable (hm : 0 < m)
include hm

theorem coarse {M A B u E D T : ℝ} (hM : 0 < M) (hu : 0 ≤ u)
    (hr : realBounds r m A B u E) (hc : phaseBound r M A B D)
    (he : 0 ≤ E) (hD : 0 ≤ D)
    (hs : u*(3+2*D)+4*E ≤ 1/2) {g : r.gaugeConfig → ℝ}
    (hg : Integrable g (law r M)) (h₀ : ∀ᵐ U ∂law r 0, 0 ≤ g U)
    (hT : (∫ U, g U ∂law r M) ≤ (∫ U, g U ∂law r 0)+T)
    (hδ : miss r M g + falseAlarm r g + T ≤ 1/4) :
    goldStep^2 * moment r m ≤ 16*(u*(3+2*D)+4*E) :=
  constant_tolerance r m hm hu hr hc
    (by linarith only [compare r M g hM hg h₀ hT,hδ]) he hD hs

theorem same_coarse {A B E T : ℝ} (hr : realBounds r m A B 1 E)
    (hc : phaseBound r m A B E) (he : 0 ≤ E) (hE : E ≤ 1/12)
    {g : r.gaugeConfig → ℝ} (hg : Integrable g (law r m))
    (h₀ : ∀ᵐ U ∂law r 0, 0 ≤ g U)
    (hT : (∫ U, g U ∂law r m) ≤ (∫ U, g U ∂law r 0)+T)
    (hδ : miss r m g + falseAlarm r g + T ≤ 1/4) :
    goldStep^2 * moment r m ≤ 32*(12*E+4*(miss r m g + falseAlarm r g + T)) := by
  have h := compare r m g hm hg h₀ hT
  have hb : bias r m ≤ 1/2 := by linarith only [h,hδ]
  linarith only [same_mass r m hm hr hc hb he hE,h]

#print axioms XuGap.WardImbalance.coarse
#print axioms XuGap.WardImbalance.same_coarse

end XuGap.WardImbalance
