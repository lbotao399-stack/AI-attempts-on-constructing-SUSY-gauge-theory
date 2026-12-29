import XuGap.RetainedMarginal

/-!
# One joint event with both norms and the same positive linear envelope

The event can depend on every auxiliary choice. Only the link
marginal is used for total vacuum normalization.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω J : Type} [MeasurableSpace Ω] (r : XuGap.ActualU1FiniteRegulator)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {U : Ω → r.gaugeConfig} (hu : Measurable U)
    {y : Ω → J → Line r.geometry.n} (hy : ∀ i, RegularLine (fun w => y w i))
    (l : List J) {m : ℝ} (h : 0 ≤ m) (h' : m ≤ 1)

include hu

theorem void_integrable (m : ℝ) :
    Integrable (fun w => positiveRead r m [] [] (U w)) μ := by
  have hc := Complex.continuous_ofReal.comp (positive_continuous r m [] [])
  have hp := ((limited_pull hu hc).integrable μ).re
  simpa only [Complex.ofReal_re,Function.comp_def] using hp

include hy h h'

theorem full_integrable :
    let g := fun w => chargeWeight r m (U w)
    let b := fun w => l.map (y w)
    Integrable (fun w => g w * √(fullSquares (fieldKet (U w) m) (b w) 1)) μ ∧
    Integrable (fun w => g w * √(fullSquares (inserted (U w) m) (b w) 1)) μ ∧
    Integrable (fun w => positiveRead r m (b w) [] (U w)) μ := by
  let x : Ω → Empty → Line r.geometry.n := fun _ i => i.elim
  have hx : ∀ i, RegularLine (fun w => x w i) := fun i => i.elim
  exact ⟨(history_physical r μ hu hy hx l [] h h').1,
    (history_inserted r μ hu hy hx l [] h h').1,ticket_integrable r m hu hy hx l [] μ⟩

theorem event_chain (E : Set Ω) (hp : μ.map U = linkMeasure r.geometry.n) :
    let g := fun w => chargeWeight r m (U w)
    let b := fun w => l.map (y w)
    let v := fun w => positiveRead r m [] [] (U w)
    let p := fun w => g w * √(fullSquares (fieldKet (U w) m) (b w) 1)
    let t := fun w => g w * √(fullSquares (inserted (U w) m) (b w) 1)
    let q := fun w => positiveRead r m (b w) [] (U w)
    (∫ w, v w ∂μ) = 1 ∧
    0 ≤ (∫ w in E, v w ∂μ) ∧
    (∫ w in E, v w ∂μ) ≤ ∫ w in E, p w ∂μ ∧
    (∫ w in E, p w ∂μ) ≤ ∫ w in E, t w ∂μ ∧
    (∫ w in E, t w ∂μ) ≤ ∫ w in E, q w ∂μ := by
  obtain ⟨a,b,c⟩ := full_integrable r μ hu hy l h h'
  have hs := fun w => full_sandwich r h h' (l.map (y w)) (U w)
  exact ⟨void_integral r μ hu h h' hp,integral_nonneg (fun w => positive_sign r [] h h' [] (U w)),
    integral_mono (void_integrable r μ hu m).integrableOn a.integrableOn (fun w => (hs w).1),
    integral_mono a.integrableOn b.integrableOn (fun w => (hs w).2.1),
    integral_mono b.integrableOn c.integrableOn (fun w => (hs w).2.2)⟩

#print axioms XuGap.OriginalMeasure.Occupied.Mass.void_integrable
#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_integrable
#print axioms XuGap.OriginalMeasure.Occupied.Mass.event_chain

end XuGap.OriginalMeasure.Occupied.Mass
