import XuGap.RetainedHistory
import XuGap.RetainedWeight

/-!
# Boundedness and measurability on a joint history

The link map and the random labels are tested separately. In
particular a label may depend on all the links and other variables.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω J K : Type} [MeasurableSpace Ω] (r : XuGap.ActualU1FiniteRegulator)
    (m : ℝ) {U : Ω → r.gaugeConfig} (hu : Measurable U)
include hu

theorem pull_ket (W : r.gaugeConfig → Ket r.slots)
    (hw : ∀ a, Continuous (fun V => (gaugeDensity r.beta V : ℂ) * W V a)) :
    LimitedKet (fun w => (chargeWeight r m (U w) : ℂ) • W (U w)) :=
  fun a => limited_pull hu (charge_continuous r m W hw a)

theorem pull_inserted :
    LimitedKet (fun w => (chargeWeight r m (U w) : ℂ) • inserted (U w) m) :=
  pull_ket r m hu (fun V => inserted V m) (fixed_inserted r m)

theorem pull_physical :
    LimitedKet (fun w => (chargeWeight r m (U w) : ℂ) • fieldKet (U w) m) :=
  pull_ket r m hu (fun V => fieldKet V m) (fixed_field r m)

variable {y : Ω → J → Line r.geometry.n} (hy : ∀ i, RegularLine (fun w => y w i))
    {x : Ω → K → Line r.geometry.n} (hx : ∀ i, RegularLine (fun w => x w i))
    (l : List J) (a : List K)
include hy hx

theorem limited_tickets :
    Limited (fun w => (ticket U (fun z => chargeWeight r m (U z))
      (fun z => l.map (y z)) x m w a : ℂ)) := by
  have b := tame_product hy l (tame_pairs hx a)
  have h := b _ (pull_inserted r m hu)
  simp only [LinearMap.smul_apply,smul_eq_mul] at h
  change Limited (fun w => (positiveRead r m (l.map (y w)) (a.map (x w)) (U w) : ℂ))
  simp only [positive_linear]
  exact h

theorem ticket_integrable (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun w => ticket U (fun z => chargeWeight r m (U z))
      (fun z => l.map (y z)) x m w a) μ := by
  have h := ((limited_tickets r m hu hy hx l a).integrable μ).re
  simpa only [Complex.ofReal_re,Function.comp_def] using h

#print axioms XuGap.OriginalMeasure.Occupied.Mass.pull_ket
#print axioms XuGap.OriginalMeasure.Occupied.Mass.pull_inserted
#print axioms XuGap.OriginalMeasure.Occupied.Mass.pull_physical
#print axioms XuGap.OriginalMeasure.Occupied.Mass.limited_tickets
#print axioms XuGap.OriginalMeasure.Occupied.Mass.ticket_integrable

end XuGap.OriginalMeasure.Occupied.Mass
