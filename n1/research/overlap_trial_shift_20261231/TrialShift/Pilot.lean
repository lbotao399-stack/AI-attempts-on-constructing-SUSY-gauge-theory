import TrialShift.Drift
import TrialShift.Picard
import TrialShift.Narrow

/-! A trial for the longer box supplies both samples. The common coarse and fine cutoffs need no new spacing input. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

open LatticeGap LatticeDag LatticeDag.Energy

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {K : ℕ}

def Sample.replace (A : Sample n) (w : Trial n) (hw : w ∈ box A.fit.c A.fit.R) : Sample n :=
  { A with trial := w, within_box := hw }

universe u v

theorem paired {F : CouplingFamily} {C κ : ℝ} {d i : ℕ}
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (A : Sample.{u} n) (B : Sample.{v} (n+K))
    (ar : A.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β ((i+1)*d) n))
    (br : B.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β (i*d) (n+K)))
    (w : Trial (n+K)) (hw : w ∈ box B.fit.c B.fit.R)
    (small : cost B.fit B.source (mid F.lo (F.lo+4*C)) w +
      |mid F.lo (F.lo+4*C)| ≤ A.fit.r 0/4)
    (align : ∀ s, ‖B.fit.c (move K s) - A.fit.c s‖ ≤ A.fit.R s/4)
    (room : ∀ s, B.fit.R (move K s) ≤ 2*A.fit.R s)
    {M : ℝ} (compare : ∀ s, ‖mismatch K A.fit A.source B.fit B.source w s‖ ≤ M)
    (price : 200 * (drift K A.fit B.fit C + M) +
      cost B.fit B.source (mid F.lo (F.lo+4*C)) w ≤ 98*C) :
    ReadPair.{u,v} (strip F hc width) κ C d K i n := by
  have hv := numerical_room A.fit B.fit B.source w B.match_on hw _ small align room
  exact ⟨A.replace _ hv,B.replace w hw,ar,br,
    passes_strip K A.fit A.source B.fit B.source w C B.match_on hw compare price⟩

end TrialShift

#print axioms TrialShift.paired
