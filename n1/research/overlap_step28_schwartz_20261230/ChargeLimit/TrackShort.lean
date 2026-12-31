import ChargeLimit.TrackOrder
import ChargeLimit.TrackOrdered
import ChargeLimit.FreeSubsequence

/-! One-sided Wick comparisons on the original two-index array.
The scale, normalization, and order of the four limits survive
the selection. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Mesh
open Ordered Coordinates Tubes
variable {k n : ℕ} {Z : Grid} {σ : ℕ → Stage}


structure Wick (Z : Grid) (g : Test) (r z : ℕ → ℝ) : Prop where
  pos : ∀ q, 0 < r q
  scale : Tendsto r atTop (𝓝[>] 0)
  two : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ᶠ s in nested,
    ‖Free.normPair (finite Z s) g (r q) (z q) - Free.mean g‖ ≤ ε
  four : ∀ᶠ j : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ᶠ s in nested,
    (Free.normDouble (finite Z s) g (r q) (z q) j).re ≤ (Free.doubleMean g j).re + ε

def Short (Z : Grid) :=
  ∃ (g : Test) (r z : ℕ → ℝ), Free.Probe g ∧ Free.Matched r z ∧ Wick Z g r z

theorem Wick.tracked {g : Test} {r z : ℕ → ℝ} (h : Wick Z g r z) :
    Track (fun σ => Free.LatticeComparison (Z.curve σ).full g r z) := by
  have ht := Track.upper
    (F := fun q s => ‖Free.normPair (finite Z s) g (r q) (z q) - Free.mean g‖)
    (b := 0) (fun ε he => by simpa only [zero_add] using h.two ε he)
  have hf := Track.eventually (h.four.mono fun _ hj => Track.upper hj)
  refine (ht.both hf).mono fun σ hu => ⟨h.pos,h.scale,?_,hu.2⟩
  intro ε he
  have hw := hu.1 ε he
  simp only [zero_add] at hw
  exact hw

theorem Short.tracked (h : Short Z) : Track (fun σ => Free.LatticeShort (Z.curve σ).full) := by
  obtain ⟨g,r,z,hs,hm,hw⟩ := h
  exact hw.tracked.mono fun _ ht => ⟨g,r,z,hs,hm,ht⟩

end ChargeLimit.Heat.Mesh
