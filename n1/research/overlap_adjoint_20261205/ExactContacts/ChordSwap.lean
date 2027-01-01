import ExactContacts.ChordFibres

/-!
# Fubini for the deformed link neighbourhood
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open MeasureTheory XuGap.MagneticGrid XuGap.ActualU1GaugeContinuityU01
open Marked
variable {n : ℕ} {r ε : ℝ} {V U W : Config n}

local instance linkProb (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

variable (V : Config n) (t ε : ℝ) (f : Config n → ℝ)

def kernel (U W : Config n) : ℝ :=
  (movingPairs V t ε).indicator (fun z => f z.2) (U,W)

theorem kernel_finite (c : Continuous f) (r : ℝ) :
    Integrable (Function.uncurry (kernel V t ε f))
      (((linkMeasure n).restrict (patch 1 r)).prod (linkMeasure n)) := by
  have d : Continuous (fun z : Config n × Config n => f z.2) := c.comp continuous_snd
  change Integrable ((movingPairs V t ε).indicator (fun z => f z.2)) _
  exact (d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (moving_measurable _ _ _)

theorem kernel_left (U : Config n) :
    ∫ W, kernel V t ε f U W ∂linkMeasure n =
      ∫ W in patch (transport V t U) ε, f W ∂linkMeasure n := by
  classical
  rw [←integral_indicator (patch_measurable _ _)]
  apply integral_congr_ae
  refine .of_forall fun W => ?_
  have e : (U,W) ∈ movingPairs V t ε ↔ W ∈ patch (transport V t U) ε := Iff.rfl
  rw [kernel,indicator_apply,indicator_apply]
  simp only [e]

theorem kernel_right (W : Config n) (r : ℝ) :
    ∫ U in patch 1 r, kernel V t ε f U W ∂linkMeasure n =
      ((linkMeasure n).restrict (patch 1 r)).real (sourceBall V W t ε) * f W := by
  classical
  have e : (fun U => kernel V t ε f U W) =
      (sourceBall V W t ε).indicator (fun _ => f W) := by
    funext U
    have i : (U,W) ∈ movingPairs V t ε ↔ U ∈ sourceBall V W t ε := Iff.rfl
    rw [kernel,indicator_apply,indicator_apply]
    simp only [i]
  rw [e,integral_indicator (source_measurable _ _ _ _),setIntegral_const,smul_eq_mul]

theorem bounded_comp (c : Continuous f) (g : Config n → Config n) (m : Measurable g) :
    Integrable (fun U => f (g U)) (linkMeasure n) := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact (integrable_const C).mono' (c.measurable.comp m).aestronglyMeasurable
    (.of_forall fun x => h (g x) (mem_univ _))

end ExactContacts.Radial
