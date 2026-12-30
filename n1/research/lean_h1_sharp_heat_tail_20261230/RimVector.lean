import RimBand
import RimCompact
import RimMass
import RealEnd

/-!
# Realize the prescribed measure class inside the physical smooth space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem realize (s : SYM T) {e h : ℝ} (he : 0 < e)
    (best : ∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e))
    {ν : Measure ℝ} (a : ν univ = 1)
    (z : ∀ s : Set ℝ, MeasurableSet s → (ν s = 0 ↔ volume (s ∩ Ioc e (e+h)) = 0)) :
    ∃ v : T.U.smooth, Energy.Law T v ν ∧ ‖(v : T.H)‖ = 1 ∧
      ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 := by
  have p := band_ae z
  have r := (Realization.full.2.2.2.1 s e he best ν).mpr
  have m : IsFiniteMeasure ν := ⟨by rw [a];exact ENNReal.one_lt_top⟩
  have l : ∀ w : Set ℝ, MeasurableSet w → 0 ∉ w → volume (w ∩ Ioi e) = 0 → ν w = 0 := by
    intro w mw _ hw
    exact (z w mw).mpr (measure_mono_null (show w ∩ Ioc e (e+h) ⊆ w ∩ Ioi e from fun _ g => ⟨g.1,g.2.1⟩) hw)
  obtain ⟨v,hv⟩ := r ⟨m,moments (p.mono fun _ hu => hu.2),l⟩
  refine ⟨v,hv,?_,(pin s hv Realization.full.1.1).mp ?_⟩
  · have e1 := mass hv
    rw [a,ENNReal.toReal_one] at e1
    nlinarith [norm_nonneg (v : T.H)]
  · rw [measure_zero_iff_ae_nmem]
    filter_upwards [p] with u hu
    exact (lt_trans he hu.1).ne'

#print axioms GoT.SlowEdge.realize
end GoT.SlowEdge
