import ChargeLimit.UltravioletAnnulus
import ChargeLimit.UltravioletGrid

/-! The lower bound in measured distance, directly on both forms
of the bare data. All three constants are independent of the mesh. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}
open Coordinates Heat.Mesh

theorem necessary (hl : L.Scaling) (hs : Free.LatticeShort L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∀ᶠ n in atTop, Detected δ ε M L n := by
  obtain ⟨g,s,z,hg,hz,h⟩ := hs
  obtain ⟨b,B,δ,hb,_,hδ,he⟩ := separated_sites hl hg hz h
  exact ⟨(2*b)^6/4*δ,by positivity,fun _ hε M =>
    annulus (R:=fun _ => L) (j:=id) hl.spacing h.scale h.pos hb he hε M⟩

theorem grid_necessary {Z : Grid} (hl : Z.Scaling) (hs : Short Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ M : ℝ,
      ∀ᶠ u in nested, Detected δ ε M (stage Z u) 0 := by
  obtain ⟨g,s,z,hg,hz,h⟩ := hs
  obtain ⟨b,B,δ,hb,_,hδ,he⟩ := nested_sites hl hg hz h
  exact ⟨(2*b)^6/4*δ,by positivity,fun _ hε M =>
    annulus (R:=stage Z) (j:=fun _ => 0) hl.spacing h.scale h.pos hb he hε M⟩

end ChargeLimit.Ultraviolet
