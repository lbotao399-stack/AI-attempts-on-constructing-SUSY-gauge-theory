import XuGap.RetainedPull
import XuGap.RetainedGauge

/-!
# Massive coefficients on arbitrary finite joint histories

Only bounded measurable finite row families enter. All inputs
may depend on the full history. Both bounds apply to any restriction
of the same finite measure.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω J K : Type} [MeasurableSpace Ω] (r : XuGap.ActualU1FiniteRegulator)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {U : Ω → r.gaugeConfig} (hu : Measurable U)
    {y : Ω → J → Line r.geometry.n} (hy : ∀ i, RegularLine (fun w => y w i))
    {x : Ω → K → Line r.geometry.n} (hx : ∀ i, RegularLine (fun w => x w i))
    (l : List J) (j : List K)
    {m : ℝ} (h : 0 ≤ m) (h' : m ≤ 1)
include hu hy hx h h'

theorem history_inserted :
    let g := fun w => chargeWeight r m (U w)
    let b := fun w => l.map (y w)
    let R := reading g b x (fun w => inserted (U w) m) j
    Integrable R μ ∧
    (∫ w, R w ∂μ) ≤ splitSum j (fun a => ∫ w, ticket U g b x m w a ∂μ) := by
  have hg := fun w => charge_sign r h h' (U w)
  exact inserted_event U _ _ x r.geometry.even h hg (fun w => charge_support r m (U w))
    j (fun a => ticket_integrable r m hu hy hx l a μ)
    (measurable_vector (pull_inserted r m hu) hy hx l j hg).aestronglyMeasurable

theorem history_physical :
    let g := fun w => chargeWeight r m (U w)
    let b := fun w => l.map (y w)
    let R := reading g b x (fun w => fieldKet (U w) m) j
    Integrable R μ ∧
    (∫ w, R w ∂μ) ≤ splitSum j (fun a => ∫ w, ticket U g b x m w a ∂μ) := by
  have hg := fun w => charge_sign r h h' (U w)
  exact physical_event U _ _ x r.geometry.even h hg (fun w => charge_support r m (U w))
    j (fun a => ticket_integrable r m hu hy hx l a μ) h'
    (measurable_vector (pull_physical r m hu) hy hx l j hg).aestronglyMeasurable

#print axioms XuGap.OriginalMeasure.Occupied.Mass.history_inserted
#print axioms XuGap.OriginalMeasure.Occupied.Mass.history_physical

end XuGap.OriginalMeasure.Occupied.Mass
