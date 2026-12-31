import OrderedIndex.Window

/-! A finite list of allowed zero-mode counts. The integrable restriction uses the same denominator including when the allowed numerator vanishes. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
namespace OrderedIndex

def levels (d : ℕ) : Finset ℕ :=
  (Finset.range (d / 3 + 1)).filter fun m => m % 4 = 2

theorem mem_levels {d m : ℕ} : m ∈ levels d ↔ visible d m := by
  simp only [levels, Finset.mem_filter, Finset.mem_range, visible]
  omega

theorem levels_count (d : ℕ) : (levels d).card = (d + 6) / 12 := by
  have h : levels d = (Finset.range ((d + 6) / 12)).image (fun j => 4*j+2) := by
    ext m
    rw [mem_levels, Finset.mem_image]
    simp only [Finset.mem_range, visible]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨m / 4, by omega, by omega⟩
    · rintro ⟨j,a,b⟩
      omega
  have hinj : Injective (fun j : ℕ => 4*j+2) := by
    intro a b e
    change 4 * a + 2 = 4 * b + 2 at e
    omega
  rw [h, Finset.card_image_of_injective _ hinj, Finset.card_range]

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) (d : Mark → ℕ) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim (d p))

def restricted : Config (tr.size i N) → ℂ :=
  cut (regulator tr i N) (w.map d).sum (observed R i N w)

include h

theorem restriction :
    exceptional (regulator tr i N) (observed R i N w) = restricted R i N d w :=
  funext fun U => window _ _ (observed_cost R i N d w h U)

theorem restricted_integrable :
    Integrable (restricted R i N d w) (linkMeasure (tr.size i N)) := by
  rw [← restriction R i N d w h]
  exact observed_integrable _ _ _ _

theorem signed_window :
    remainder R i N w = (∫ U, restricted R i N d w U ∂linkMeasure (tr.size i N)) /
      denominator (n := tr.size i N) (tr.β i N) 0 := by
  rw [remainder,bad,restriction R i N d w h]
  rfl

theorem below_six (e : (w.map d).sum < 6) : remainder R i N w = 0 := by
  have he : restricted R i N d w = 0 := by
    funext U
    have hn : ¬ visible (w.map d).sum (modeCount (regulator tr i N) U) := by
      unfold visible
      omega
    exact if_neg hn
  rw [signed_window R i N d w h, he, Pi.zero_def, integral_zero, zero_div]

end OrderedIndex

#print axioms OrderedIndex.mem_levels
#print axioms OrderedIndex.levels_count
#print axioms OrderedIndex.restriction
#print axioms OrderedIndex.restricted_integrable
#print axioms OrderedIndex.signed_window
#print axioms OrderedIndex.below_six
