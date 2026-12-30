import PairedWords.CenteredChart
import PairedWords.Strict

/-! Exact side assignment of every nonzero profile sample and all its derivatives. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {k : ℕ}
open LatticeMove
open TwistedVacuum
variable (tr : Trajectory) (i N : ℕ) (μ : Fin 4)

theorem position_sign (h : EvenBox (tr.size i N)) (x : Site (tr.size i N)) :
    0 < position tr i N μ x μ ↔ ¬ low (μ - 1) x := by
  rw [position_axis,mul_pos_iff_of_pos_left (tr.a_pos N)]
  have hm : (tr.size i N : ℝ) / 2 = ((tr.size i N / 2 : ℕ) : ℝ) := by
    apply (div_eq_iff (two_ne_zero' ℝ)).mpr
    exact_mod_cast (h.twice.symm.trans (Nat.mul_comm _ _))
  rw [hm]
  unfold low
  by_cases e : (coord x (μ-1)).val < tr.size i N / 2
  · have hl : ((coord x (μ-1)).val : ℝ) + 1 ≤ ((tr.size i N / 2 : ℕ) : ℝ) := by
      exact_mod_cast e
    simp only [e,not_true,iff_false]
    linarith
  · have hl : ((tr.size i N / 2 : ℕ) : ℝ) ≤ ((coord x (μ-1)).val : ℝ) := by
      exact_mod_cast le_of_not_gt e
    exact iff_of_true (by linarith) e

variable {δ : ℝ} {A : Set Label} {w : Word} {p : Mark}

theorem right_sample (h : EvenBox (tr.size i N)) (hd : 0 < δ)
    (hw : Strict tr i μ δ A w) (hp : p ∈ w)
    (γ : List (Fin 4)) (x : Site (tr.size i N))
    (hs : profile γ (shiftT (delta tr μ N) p.2) (tr.pos i N x) ≠ 0) :
    ¬ low (μ - 1) x := by
  have hm := shiftT_supp (not_not.mp (mt LatticeMove.profile_zero hs))
  exact (position_sign tr i N μ h x).mp (hd.trans_le (hw.2.2.1 p hp _ hm))

theorem left_sample (h : EvenBox (tr.size i N)) (hd : 0 < δ)
    (hw : Strict tr i μ δ A w) (hp : p ∈ w)
    (γ : List (Fin 4)) (x : Site (tr.size i N))
    (hs : profile γ (shiftT (delta tr μ N) (reflT μ p.2)) (tr.pos i N x) ≠ 0) :
    low (μ - 1) x := by
  have hm := reflT_supp (shiftT_supp (not_not.mp (mt LatticeMove.profile_zero hs)))
  have ha := hd.trans_le (hw.2.2.1 p hp _ hm)
  change 0 < LatticeDag.BoundsSplit.flip μ (position tr i N μ x) μ at ha
  rw [← position_reflect,position_sign _ _ _ _ h,opposite h,not_not] at ha
  exact ha

#print axioms PairedWords.position_sign
#print axioms PairedWords.right_sample
#print axioms PairedWords.left_sample

end PairedWords
end
