import PairedWords.OrderedTests
import LatticeDag.Ordered.Large

/-! Quantifiers for fixed-period pointwise boundedness, preserving the label dependence of ManyFieldsO. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}

def PointBound (D : Notes tr) (i : ℕ) (A : Set Label) : Prop :=
  ∀ (ε : ℝ) (w : Word), 0 < ε → (∀ p ∈ w, p.1 ∈ A) → Inside tr i ε w → w.Pairwise (Sep ε) →
    ∃ C : ℝ, ∀ᶠ N in atTop, ‖wordO D.R D.z i N w‖ ≤ C

def ScalarContinuous (D : Notes tr) (i : ℕ) (A : Set Label) : Prop :=
  ∀ N, ∀ V ∈ A, Continuous (D.z i N V)

theorem points_finite {D : Notes tr} (h : ManyFieldsO D)
    (A : Finset Label) (ha : ∀ V ∈ A, V ∈ D.G) :
    ∀ᶠ i in atTop, PointBound D i A := by
  obtain ⟨C,K,r,H⟩ := h A ha
  filter_upwards [H] with i hi ε w hε hv hw hs
  have hle : min ε 1 ≤ ε := min_le_left _ _
  refine ⟨_,hi _ w (lt_min hε zero_lt_one) (min_le_right _ _) hv ?_ ?_⟩
  · exact fun p hp x hx μ => (hw p hp x hx μ).trans (sub_le_sub_left hle _)
  · exact hs.imp fun he x hx y hy => hle.trans (he x hx y hy)

#print axioms PairedWords.PointBound
#print axioms PairedWords.ScalarContinuous
#print axioms PairedWords.points_finite

end PairedWords
end
