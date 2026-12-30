import PairedWords.ShiftLimit

/-! Use an arbitrary ordered list, including the empty list. -/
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

variable {D : Notes tr} {i : ℕ} {δ : ℝ} {A : Set Label}

theorem as_word (w : Word) :
    wordAt (fun j => (w.get j).1) (fun j => (w.get j).2) = w :=
  List.ofFn_get w

theorem move_word (h : Conventions D) (hz : ScalarContinuous D i A) (b : PointBound D i A)
    (w : Word) (hv : ∀ p ∈ w, p.1 ∈ A)
    (hδ : 0 < δ) (hw : Inside tr i δ w) (hs : w.Pairwise (Sep δ))
    {v : ℕ → E4} (t : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N => wordO D.R D.z i N (w.map (shiftM (v N))) -
      wordO D.R D.z i N w) atTop (𝓝 0) := by
  have b1 := move_read (V := fun j => (w.get j).1) (f := fun j => (w.get j).2)
    h hz b (fun j => hv _ (List.get_mem _ _)) hδ
    (by rwa [as_word]) (by rwa [as_word]) t
  rwa [as_word] at b1

theorem move_eventually (h : Conventions D) (b : ManyFieldsO D)
    (hz : ∀ᶠ i in atTop, ScalarContinuous D i D.G)
    (T : Finset Label) (hT : ∀ p ∈ T, p ∈ D.G) :
    ∀ᶠ i in atTop, ∀ w : Word, (∀ p ∈ w, p.1 ∈ T) →
      ∀ δ : ℝ, 0 < δ → Inside tr i δ w → w.Pairwise (Sep δ) →
      ∀ v : ℕ → E4, Tendsto v atTop (𝓝 0) →
        Tendsto (fun N => wordO D.R D.z i N (w.map (shiftM (v N))) -
          wordO D.R D.z i N w) atTop (𝓝 0) := by
  filter_upwards [points_finite b T hT,hz] with i hb hi w hw δ hδ hm hs v t
  exact move_word h (fun N p hp => hi N p (hT p hp)) hb w hw hδ hm hs t

#print axioms PairedWords.as_word
#print axioms PairedWords.move_word
#print axioms PairedWords.move_eventually

end PairedWords
end
