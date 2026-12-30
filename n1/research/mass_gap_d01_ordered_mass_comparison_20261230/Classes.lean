import OrderedMass.Tied
import LatticeDag.Ordered.Bridge

/-! Whole-box controls for the ordered comparison and the shorter zero-mass words. -/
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

abbrev Order := Finset Label → ℕ → ℕ

def InsideComparison (R : Renormalization tr) (z : Subtraction) (D : Notes tr) : Prop :=
  ∃ r : Order, ∀ᶠ i in atTop, ∀ (𝓥 : Finset Label) (k : ℕ) (δ M η : ℝ),
    (∀ V ∈ 𝓥, V ∈ D.G) → 0 < δ → 0 < η →
    ∀ᶠ N in atTop, ∀ w, Plain tr i 𝓥 k (r 𝓥 k) δ M w →
      ‖wordO R z i N w - wordO D.R D.z i N w‖ ≤ η

def Shorter (D : Notes tr) : Prop :=
  ∃ r : Order, ∀ᶠ i in atTop, ∀ (𝓥 : Finset Label) (k : ℕ) (δ M : ℝ),
    (∀ V ∈ 𝓥, V ∈ D.G) → 0 < δ → ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ N in atTop, ∀ w, Plain tr i 𝓥 k (r 𝓥 k) δ M w → w.length < k →
      ‖wordO D.R D.z i N w‖ ≤ K

theorem decrease (h : Plain tr i 𝓥 k r δ M w) (hr : r' ≤ r) :
    Plain tr i 𝓥 k r' δ M w :=
  ⟨h.len,h.label,h.inside,fun p hp j hj => h.norm p hp j (hj.trans hr),h.sep⟩

theorem subword {s : Word} (h : Plain tr i 𝓥 k r δ M w) (hs : s.Sublist w) :
    Plain tr i 𝓥 k r δ M s :=
  ⟨hs.length_le.trans h.len,fun p hp => h.label p (hs.subset hp),
    fun p hp => h.inside p (hs.subset hp),fun p hp => h.norm p (hs.subset hp),
    h.sep.sublist hs⟩

theorem omit_mass (h : Plain tr i 𝓥 k r δ M w) :
    Plain (massless tr) i 𝓥 k r δ M w :=
  ⟨h.len,h.label,h.inside,h.norm,h.sep⟩

theorem one_in_class (h : Plain tr i 𝓥 k r δ M w) {p : Mark} (hp : p ∈ w) :
    Plain tr i 𝓥 k r δ M [p] :=
  subword h (List.singleton_sublist.2 hp)

#print axioms OrderedMass.Order
#print axioms OrderedMass.InsideComparison
#print axioms OrderedMass.Shorter
#print axioms OrderedMass.decrease
#print axioms OrderedMass.subword
#print axioms OrderedMass.omit_mass
#print axioms OrderedMass.one_in_class

end OrderedMass
end
