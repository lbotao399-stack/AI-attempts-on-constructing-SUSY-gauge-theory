import TrialShift.Telescope
import TrialShift.Limit

/-! A local comparison on arbitrarily late single trials supplies the edge. -/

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

theorem one_walk {F : CouplingFamily} {C κ : ℝ} {d i : ℕ}
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (A : Sample.{u} n) (B : Sample.{v} (n+K))
    (ar : A.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β ((i+1)*d) n))
    (br : B.reads κ F.lo (F.lo+4*C) (fun x => (F.tr x).β (i*d) (n+K)))
    (align : ∀ s, ‖B.fit.c (move K s) - A.fit.c s‖ ≤ A.fit.R s/4)
    (room : ∀ s, B.fit.R (move K s) ≤ 2*A.fit.R s)
    {M : ℝ} (price : 200 * (drift K A.fit B.fit C + M) < 98*C)
    (p : ∃ᶠ j in Filter.atTop,
      let w := iter B.fit j (mid F.lo (F.lo+4*C))
      ∃ (R : Fin (n+1) → A.State → B.State → Prop) (z : ℕ → ℂ) (e : ℕ → ℝ),
        Propagates K A.source B.source w R ∧
        LocalCost K A.fit A.source B.fit B.source w R z e ∧
        ∀ s : Fin (n+1), ‖z s - z 0‖ + ∑ j ∈ Finset.range s.val, e j ≤ M) :
    ReadPair.{u,v} (strip F hc width) κ C d K i n := by
  obtain ⟨j,⟨R,z,e,b,f,c⟩,a⟩ :=
    (p.and_eventually (late_probe hc width A B ar br align room price)).exists
  exact a (prefix_cost K A.fit A.source B.fit B.source _ b f c)

end TrialShift

#print axioms TrialShift.one_walk
