import ChargeLimit.PowerProbe
import ChargeLimit.WickTarget

/-! A sufficient single-profile test for the entire interaction clause.
The profile may be chosen before selecting the sector. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Ordered
open Physical

def DiagonalRunning (m : Word → ℂ) (g : Test) : Prop :=
  (∃ s, 0 < s ∧ connected m (mirror (dilate s g)) (dilate s g) ≠ 0) ∧
  ∀ (d : ℝ) (c : ℂ), c ≠ 0 →
    ¬ Tendsto (fun s => magnify m d s (mirror g) g) (𝓝[>] 0) (𝓝 c)

variable {T : QuantumTheory} (W : IsWightman T) {g : Test}

theorem running_of_diagonal (hu : (∫ x, g x) ≠ 0)
    (h : DiagonalRunning (vacuumNumber (kin W)) g) :
    RunningTwoPoint (vacuumNumber (kin W)) := by
  obtain ⟨⟨s,_,hs⟩,hz⟩ := h
  apply (running_iff _).mpr
  refine ⟨⟨_,_,hs⟩,?_⟩
  rintro ⟨d,L,hl,hp⟩
  exact hz d _ (hp.detect W hu hl) (hp (mirror g) g)

theorem interaction_of_diagonal (a : Supersymmetry T)
    (hu : (∫ x, g x) ≠ 0) (h : DiagonalRunning (vacuumNumber (kin W)) g) :
    Interacting T := (interacting_iff_two W a).mpr (running_of_diagonal W hu h)

end ChargeLimit.Ordered
