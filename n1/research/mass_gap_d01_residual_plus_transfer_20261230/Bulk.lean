import MassLift.Prices
import MassLift.Phases
import MassLift.Mixed

/-! Sufficient local input for both uniform and eventual changes of scalar. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

/-- Shared cutoff, coefficients and test convention. -/
def reset (D : Notes tr) (z : Scalar) : Notes tr := {D with z := z}

/-- A single-test bound. The order is independent of periods and separations.
The cutoff onset may depend on both. -/
def VolumeChange (D : Notes tr) (z : Scalar) : Prop :=
  ∀ A : Finset Label, (∀ V ∈ A, V ∈ D.G) →
    ∃ (L : ℝ) (r : ℕ), 0 ≤ L ∧ ∀ᶠ i in atTop, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N in atTop, ∃ E : Rates,
        (vac (massless tr) i N ≠ 0 → ∀ V f, z i N V f = D.z i N V f + E V f) ∧
        BlockRate A r (L * tr.side i ^ 4) tr i δ E

theorem volume_word {i N r : ℕ} {z : Scalar} {E : Rates} {A : Finset Label} {δ C η : ℝ}
    (hz : vac (massless tr) i N ≠ 0 → ∀ V f, z i N V f = D.z i N V f + E V f)
    (hr : BlockRate A r C tr i δ E) {w : Word} (hw : ∀ p ∈ w, p.1 ∈ A)
    (hin : Inside tr i δ w) (hδ : 0 < δ) (sep : w.Pairwise (Sep δ))
    (g : Mark → Test) (hg : ∀ p ∈ w, tsupport (g p) ⊆ tsupport p.2)
    (hu : ∀ p ∈ w, UnitTest r (g p))
    (b : Mark → ℝ) (hb : ∀ p ∈ w, 0 ≤ b p)
    (he : ∀ p ∈ w, ‖E p.1 p.2‖ ≤ ‖E p.1 (g p)‖ * b p)
    (hη : 0 ≤ η) (h : ∀ s, s.Sublist w → ‖wordVal D.R D.z i N s‖ ≤ η * (s.map b).prod) :
    ‖wordVal D.R z i N w‖ ≤ η * Real.exp (A.card * C) * (w.map b).prod := by
  let e : Mark → ℂ := fun p => E p.1 p.2
  rw [← finish D.R D.z z i N e w (fun h₀ p => hz h₀ p.1 p.2)]
  exact (translate D.R D.z i N e).payment w b _ hη
    (by intro s hs; rw [start]; exact h s hs) hb he (all_prices hr hw hin hδ sep g hg hu)

#print axioms MassLift.reset
#print axioms MassLift.VolumeChange
#print axioms MassLift.volume_word

end MassLift
end
