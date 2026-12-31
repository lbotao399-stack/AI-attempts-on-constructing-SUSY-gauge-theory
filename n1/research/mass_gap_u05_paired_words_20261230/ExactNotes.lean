import PairedWords.OrderParity
import PairedWords.ExactScalar
import PairedWords.Translation

/-! Recenter by the exact ordered mean while keeping the labels, reflections and field map. -/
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
open LatticeDag.Exchange

def exactNotes (D : Notes tr) : Notes tr := { D with z := meanO D.R }

theorem exact_conventions {D : Notes tr} (h : Conventions D) :
    Conventions (exactNotes D) := by
  refine ⟨h.span,h.theta_theta,h.orbit,?_,mean_linear D⟩
  intro V hV
  obtain ⟨p,hp,_⟩ := h.parity V hV
  refine ⟨p,hp,?_⟩
  intro hn i N f
  have e : p = 1 := (show ∀ q : ZMod 2, q ≠ 0 → q = 1 by decide) p hn
  subst p
  exact expect_odd _ _ fun U => order_parity (smear_par D.R i N (hp i N) f U)

theorem exact_continuous (D : Notes tr) (i : ℕ) (A : Set Label) :
    ScalarContinuous (exactNotes D) i A :=
  fun N V _ => mean_continuous D i N V

theorem move_exact {D : Notes tr} (h : Conventions D) {i : ℕ} {A : Set Label}
    (b : PointBound (exactNotes D) i A)
    (w : Word) (hv : ∀ p ∈ w, p.1 ∈ A)
    {δ : ℝ} (hδ : 0 < δ) (hw : Inside tr i δ w) (hs : w.Pairwise (Sep δ))
    {v : ℕ → E4} (t : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N => corrAO D.R i N (w.map (shiftM (v N))) -
      corrAO D.R i N w) atTop (𝓝 0) :=
  move_word (exact_conventions h) (exact_continuous D i A) b w hv hδ hw hs t

#print axioms PairedWords.exactNotes
#print axioms PairedWords.exact_conventions
#print axioms PairedWords.exact_continuous
#print axioms PairedWords.move_exact

end PairedWords
end
