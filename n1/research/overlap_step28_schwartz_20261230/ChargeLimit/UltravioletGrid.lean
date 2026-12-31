import ChargeLimit.UltravioletBlowup
import ChargeLimit.TrackShort

/-! The same necessity on the untouched two-index table, before any
period or subsequence is selected. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}
open Coordinates Heat.Mesh
variable {Z : Grid} {s z : ℕ → ℝ}

def stage (Z : Grid) (u : Stage) : Regulators := (Z.curve (fun _ => u)).full

theorem nested_sites (hl : Z.Scaling) (hg : Free.Probe g) (hz : Free.Matched s z)
    (h : Wick Z g s z) :
    ∃ b B δ : ℝ, 0 < b ∧ 0 < B ∧ 0 < δ ∧
      ∀ᶠ q in atTop, ∀ᶠ u in nested, Large b B δ (s q) (stage Z u) 0 :=
  tail (stage Z) (fun _ => 0) (hl.good.mono fun _ hv => hv.1) hl.spacing hg hz h.pos
    (h.two _ (half_pos (norm_pos_iff.mpr hg.mean_ne)))

theorem nested_growth (hl : Z.Scaling) (hs : Short Z)
    (A : Stage → ℝ) (ha : ∀ᶠ u in nested, ∀ x, x 0 ≠ x 1 → ‖point (stage Z u) 0 x‖ ≤ A u) :
    Tendsto A nested atTop := by
  obtain ⟨g,s,z,hg,hz,h⟩ := hs
  obtain ⟨b,B,δ,hb,_,hδ,he⟩ := nested_sites hl hg hz h
  exact must_grow (R:=stage Z) (j:=fun _ => 0) h.scale h.pos hb hδ he A ha

end ChargeLimit.Ultraviolet
