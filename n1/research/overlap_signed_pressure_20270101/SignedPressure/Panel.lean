import SignedPressure.Depth
import PressureRatio.Transfer
import PressureRatio.Negative

/-! Use the diagonal samples of PressureRatio.Transfer with the area lemma in place of the slope integral. The full row sign is tested on exactly the same weights. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift PressureRatio

variable {X : Model} {u : ℕ → ℝ}

set_option maxHeartbeats 500000 in
theorem panel_area (g : Input X u) :
    SmallOn (Icc (X.lo+X.C₁) (X.hi-X.C₁)) (depth (panel X u)) := by
  have small := PressureRatio.negative g
  obtain ⟨k,hk,hk',step⟩ := real_beta_shift (at_row g 0)
  obtain ⟨M,K,hm,cert⟩ := controls g hk
  let w : Window := ⟨X.lo,X.hi,X.C₁,k,M,rise X.R,K,hm,hk',g.raw.C₁,g.raw.space⟩
  choose G hG using cert
  let Y (i N : ℕ) : Sample w :=
    ⟨depth (panel X u) i N,speed (panel X u) i N,G i N,hG i N⟩
  have a : Fading Y X.k X.K := by
    intro δ hδ
    have tiny := g.wt.fade.eventually (gt_mem_nhds (half_pos hδ))
    filter_upwards [(tendsto_add_atTop_nat X.k).eventually tiny] with i fee
    intro N
    obtain ⟨ξ,s,h⟩ := step i N
    refine ⟨ξ,s,fun x hx => ⟨(h x hx).1, ?_⟩⟩
    have hx' := real_right_sub (at_row g 0) hx
    change -Real.log (u (i+X.k)) / X.V (i+X.k) < δ/2 at fee
    exact (cost_move g i N hx' (s.into hx) (h x hx).2 ((hG _ _).positive _ (s.into hx))).trans
      (add_le_add_left (by linarith) _)
  have b : Vanishes (Bad Y) := by
    simpa only [Bad,Y,w] using
      show Vanishes (fun i N => loss X.lo X.hi (speed (panel X u) i N)) from small
  exact depth_area a b

end SignedPressure

#print axioms SignedPressure.panel_area
