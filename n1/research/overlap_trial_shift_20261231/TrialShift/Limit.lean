import TrialShift.Pilot

/-! At a strict margin the only remaining trial estimate concerns signed prefixes along the actual shared input. -/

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

theorem late_probe {F : CouplingFamily} {C κ : ℝ} {d i : ℕ}
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (A : Sample.{u} n) (B : Sample.{v} (n+K))
    (ar : A.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β ((i+1)*d) n))
    (br : B.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β (i*d) (n+K)))
    (align : ∀ s, ‖B.fit.c (move K s) - A.fit.c s‖ ≤ A.fit.R s/4)
    (room : ∀ s, B.fit.R (move K s) ≤ 2*A.fit.R s)
    {M : ℝ} (price : 200 * (drift K A.fit B.fit C + M) < 98*C) :
    ∀ᶠ j in Filter.atTop, (∀ s, ‖mismatch K A.fit A.source B.fit B.source
      (iter B.fit j (mid F.lo (F.lo+4*C))) s‖ ≤ M) →
      ReadPair.{u,v} (strip F hc width) κ C d K i n := by
  let t := mid F.lo (F.lo+4*C)
  have hm : t ∈ Icc F.lo (F.lo+4*C) := by
    unfold t mid
    constructor <;> linarith
  have p := ar.1 t hm
  have q := br.1 t hm
  have r : 0 < A.fit.r 0/8 := by linarith [A.fit.pos 0]
  have u := tolerance B.fit B.source B.match_on t q r
  have v := tolerance B.fit B.source B.match_on t q (sub_pos.mpr price)
  filter_upwards [u,v] with j hj hk
  intro cmp
  apply paired hc width A B ar br _ (iterate_inside B.fit t q j) _ align room cmp
  · change _ + cost B.fit B.source t _ ≤ _
    linarith
  · change cost B.fit B.source t _ + |t| ≤ _
    linarith

end TrialShift

#print axioms TrialShift.late_probe
