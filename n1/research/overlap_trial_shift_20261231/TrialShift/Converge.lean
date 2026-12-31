import TrialShift.Stationary

/-! Strict slack pays for a finite number of iterations of the longer fit. -/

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

theorem late_stationary {F : CouplingFamily} {C κ : ℝ} {d i : ℕ}
    {d₀ e B₀ : ℝ} (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (A : Sample.{u} n) (B : Sample.{v} (n+K))
    (ar : A.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β ((i+1)*d) n))
    (br : B.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β (i*d) (n+K)))
    (eqC : C = 2*(K*d₀)) (hd : 0 ≤ d₀)
    (same : A.fit.x = B.fit.x) (p : tracks A.fit d₀ e) (q : tracks B.fit d₀ e)
    (room : ∀ s, B.fit.R (move K s) ≤ 2*A.fit.R s)
    (price : 200 * (2*e + (∑ j ∈ Finset.range K, B.fit.d j) + B₀) < 98*C) :
    ∀ᶠ j in Filter.atTop, (∀ s, ‖resetDiff K A.source B.source
      (iter B.fit j (mid F.lo (F.lo+4*C))) s‖ ≤ B₀) →
      ReadPair.{u,v} (strip F hc width) κ C d K i n := by
  let t := mid F.lo (F.lo+4*C)
  have hm : t ∈ Icc F.lo (F.lo+4*C) := by
    unfold t mid
    constructor <;> linarith
  have q₀ := br.1 t hm
  have a := tolerance B.fit B.source B.match_on t q₀ hc
  have b := tolerance B.fit B.source B.match_on t q₀ (sub_pos.mpr price)
  filter_upwards [a,b] with j hj hk
  intro h
  refine stationary hc width A B ar br eqC hd same p q room _
    (iterate_inside B.fit t q₀ j) hj h ?_
  change _ + cost B.fit B.source t _ ≤ _
  linarith only [hk]

end TrialShift

#print axioms TrialShift.late_stationary
