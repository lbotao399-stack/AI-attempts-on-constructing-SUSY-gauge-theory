import OrderedMass.Factors

/-! From primitive circle estimates over bounded test sets to exactly the ordered B7 statement. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}

def Window (R : Renormalization tr) (z : Subtraction) (D : Notes tr)
    (i : ℕ) (C : Word → Prop) : Prop :=
  ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, ∀ w, C w → WordTest R z D i N w (a N)

def BallInput (R : Renormalization tr) (z : Subtraction) (D : Notes tr) : Prop :=
  ∀ (V : Finset Label) (k : ℕ) (ρ ε : ℝ), (∀ x ∈ V, x ∈ D.G) → 0 < ε →
    ∃ r : ℕ, ∀ᶠ i in atTop, Window R z D i (UnitWord V k r ε (Metric.closedBall 0 ρ))

def BoxInput (R : Renormalization tr) (z : Subtraction) (D : Notes tr) : Prop :=
  ∃ r : Order, ∀ᶠ i in atTop, ∀ (V : Finset Label) (k : ℕ) (δ M : ℝ),
    (∀ x ∈ V, x ∈ D.G) → 0 < δ → Window R z D i (Plain tr i V k (r V k) δ M)

theorem Window.compare {C : Word → Prop} (h : Window R z D i C) (he : 0 < η) :
    ∀ᶠ N in atTop, ∀ w, C w → ‖wordO R z i N w - wordO D.R D.z i N w‖ ≤ η := by
  obtain ⟨a,ha,hw⟩ := h
  filter_upwards [hw,ha.eventually (ge_mem_nhds (half_pos he))] with N hw hN
  intro w h
  exact (finite_comparison (hw w h)).trans (by change a N ≤ η/2 at hN; linarith)

theorem ordered_mass (h : BallInput R z D) : LatticeDag.Ordered.MassComparisonO R z D := by
  intro V k ρ ε hV hε
  obtain ⟨r,hr⟩ := h V k ρ ε hV hε
  exact ⟨r,hr.mono fun _ hw _ hη => hw.compare hη⟩

theorem in_box (h : BoxInput R z D) : InsideComparison R z D := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,hr.mono fun _ hw V k δ M _ hV hδ hη => (hw V k δ M hV hδ).compare hη⟩

theorem ordered_box (h : BoxInput R z D) : LatticeDag.Ordered.MassComparisonO R z D :=
  mass_of_boxes (in_box h)

#print axioms OrderedMass.Window
#print axioms OrderedMass.BallInput
#print axioms OrderedMass.BoxInput
#print axioms OrderedMass.Window.compare
#print axioms OrderedMass.ordered_mass
#print axioms OrderedMass.in_box
#print axioms OrderedMass.ordered_box

end OrderedMass
end
