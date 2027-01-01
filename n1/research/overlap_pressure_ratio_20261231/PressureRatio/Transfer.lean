import PressureRatio.Shift
import PressureRatio.Controls
import PressureRatio.Histories

/-! A vanishing weight price per volume suffices for the positive clipped loss. The measure and the cutoff order agree with RealSlopes.real_transfer. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

set_option maxHeartbeats 500000 in
theorem transfer (g : Input X u) (small : Vanishes (negativeLoss (panel X u))) :
    Vanishes (positiveLoss (panel X u)) := by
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
  have h := passage a b
  unfold positiveLoss
  simpa only [good,Y,w,panel,sharePair,tilt] using h

end PressureRatio

#print axioms PressureRatio.transfer
