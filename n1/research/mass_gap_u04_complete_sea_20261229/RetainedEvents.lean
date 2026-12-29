import XuGap.RetainedDominance

/-!
# Original and rescaled vectors under one event restriction

All the integrals have the same measure, which may be restricted to
an arbitrary event. The empty compulsory list keeps all occupations
of the output. No inverse vacuum is used on vanishing strata.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] (U : Ω → Config n) (g : Ω → ℝ)
    (l : Ω → List (Line n)) (x : Ω → J → Line n)
    {m β : ℝ} (e : Even n) (h : 0 ≤ m) (hg : ∀ w, 0 ≤ g w)
    (supp : ∀ w, g w ≠ 0 → gaugeDensity β (U w) ≠ 0)
    (j : List J) (hi : ∀ a, Integrable (fun w => ticket U g l x m w a) μ)
include e h hg supp hi

theorem inserted_event
    (hr : AEStronglyMeasurable (reading g l x (fun w => inserted (U w) m) j) μ) :
    Integrable (reading g l x (fun w => inserted (U w) m) j) μ ∧
    (∫ w, reading g l x (fun w => inserted (U w) m) j w ∂μ) ≤
      splitSum j (fun a => ∫ w, ticket U g l x m w a ∂μ) :=
  event_bound j _ _ hi (ticket_sign U g l x e h hg supp) hr
    (fun w => mul_nonneg (hg w) (Real.sqrt_nonneg _))
    (ticket_pointwise U g l x hg _ j (fun w t => retained_mixed e (supp w t) h _ _))

theorem physical_event (h1 : m ≤ 1)
    (hr : AEStronglyMeasurable (reading g l x (fun w => fieldKet (U w) m) j) μ) :
    Integrable (reading g l x (fun w => fieldKet (U w) m) j) μ ∧
    (∫ w, reading g l x (fun w => fieldKet (U w) m) j w ∂μ) ≤
      splitSum j (fun a => ∫ w, ticket U g l x m w a ∂μ) :=
  event_bound j _ _ hi (ticket_sign U g l x e h hg supp) hr
    (fun w => mul_nonneg (hg w) (Real.sqrt_nonneg _))
    (ticket_pointwise U g l x hg _ j (fun w t => physical_mixed e (supp w t) h h1 _ _))

#print axioms XuGap.OriginalMeasure.Occupied.Mass.inserted_event
#print axioms XuGap.OriginalMeasure.Occupied.Mass.physical_event

end XuGap.OriginalMeasure.Occupied.Mass
