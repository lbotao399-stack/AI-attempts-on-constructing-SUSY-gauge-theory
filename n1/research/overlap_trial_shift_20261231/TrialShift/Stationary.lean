import TrialShift.Pilot
import TrialShift.Reset

/-! Finite signed prefixes at one fixed pair of displacements suffice at any depth. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

open LatticeGap LatticeDag LatticeDag.Energy

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {K : ℕ}

universe u v

theorem stationary {F : CouplingFamily} {C κ : ℝ} {d i : ℕ}
    {d₀ e B₀ : ℝ} (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (A : Sample.{u} n) (B : Sample.{v} (n+K))
    (ar : A.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β ((i+1)*d) n))
    (br : B.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β (i*d) (n+K)))
    (eqC : C = 2*(K*d₀)) (hd : 0 ≤ d₀)
    (same : A.fit.x = B.fit.x) (p : tracks A.fit d₀ e) (q : tracks B.fit d₀ e)
    (room : ∀ s, B.fit.R (move K s) ≤ 2*A.fit.R s)
    (w : Trial (n+K)) (hw : w ∈ box B.fit.c B.fit.R)
    (r : cost B.fit B.source (mid F.lo (F.lo+4*C)) w ≤ C)
    (estimate : ∀ s, ‖resetDiff K A.source B.source w s‖ ≤ B₀)
    (price : 200 * (2*e + (∑ j ∈ Finset.range K, B.fit.d j) + B₀) +
      cost B.fit B.source (mid F.lo (F.lo+4*C)) w ≤ 98*C) :
    ReadPair.{u,v} (strip F hc width) κ C d K i n := by
  let t := mid F.lo (F.lo+4*C)
  have h : 2*C ≤ A.fit.r 0 / 8 := by
    have z : F.lo ≤ F.lo + 4*C := by linarith
    linarith [(abs_le.mp (ar.1 _ (left_mem_Icc.mpr z))).1,
      (abs_le.mp (ar.1 _ (right_mem_Icc.mpr z))).2]
  have m : |t| ≤ A.fit.r 0 / 8 := ar.1 _ (by unfold t mid; constructor <;> linarith)
  have s : cost B.fit B.source t w + |t| ≤ A.fit.r 0/4 := by
    change cost _ _ t _ ≤ C at r
    linarith
  have bp : 0 ≤ B₀ := (norm_nonneg _).trans (estimate 0)
  have dep := Finset.sum_nonneg (s := Finset.range K) fun j _ => B.fit.nonnegD j
  have sp : 2*e + K*d₀ ≤ A.fit.r 0/4 := by
    linarith [show 0 ≤ cost B.fit B.source (mid F.lo (F.lo+4*C)) w from norm_nonneg _]
  have hv := numerical_room A.fit B.fit B.source w B.match_on hw t s
    (centers_fit same p q hd sp) room
  refine ⟨A.replace _ hv,B.replace w hw,ar,br,?_⟩
  have z (s : Fin (n+1)) :
      ‖diff K A.fit A.source B.fit B.source w C s‖ ≤
        2*e + (∑ j ∈ Finset.range K, B.fit.d j) + B₀ := by
    rw [eqC]
    exact native_bound K A.fit A.source B.fit B.source w same p q B.match_on hw (estimate s)
  apply uniform K A.fit A.source B.fit B.source w F.lo (F.lo + 4*C) C z
  linarith only [price]

end TrialShift

#print axioms TrialShift.stationary
