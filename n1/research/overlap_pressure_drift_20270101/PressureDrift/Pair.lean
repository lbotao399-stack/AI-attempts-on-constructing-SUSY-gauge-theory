import PressureDrift.Create

/-! Bound the direction that matters on a pair of affordable endpoints. Differentiate the compensated logarithms across the endpoints, even if the physical equalities hold only on the closed interval. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def Falls (F : CouplingFamily) (G g : ℝ → ℝ) (W ε : ℝ) : Prop :=
  ∀ x ∈ F.I, ∀ y ∈ F.I, x ≤ y → G x ≤ W → G y ≤ W → g y ≤ g x + ε

theorem two_prices (size : PartitionSize S) {k M B p D W : ℝ} {G : ℝ → ℝ}
    {i N : ℕ} (t : Holds S d k M B i N G)
    (hp : 0 < p) (hd : 1 ≤ D) (dom : Dominates p D) :
    Falls F G (diff S d i N) W
      (price F.lo F.hi (rise S.R) B W p D (velocityAt S d i N)) := by
  intro x hx y hy xy a b
  obtain ⟨_,s⟩ := size
  let A := S.F (i*d) N
  let P := S.FP (i*d) N
  let V := vol S d i
  have ders (z : ℝ) (hz : z ∈ F.I) :
      HasDerivAt (potential V A P) (velocityAt S d i N z) z := by
    have c := Metric.isOpen_ball.mem_nhds (VacuumShare.inside S hz)
    obtain ⟨u,v,_⟩ := s (i*d) N
    obtain ⟨l,r⟩ := plain S hz (i*d) N
    exact (local_log (u.differentiableAt c) l).sub (local_log (v.differentiableAt c) r)
  have z := interval_bound t.2.1.some ders hp hd dom hx.1 xy hy.2 a b
  have u := (intervalIntegral.integral_nonneg xy
    (fun x _ => clip_nonneg (velocityAt S d i N x))).trans z
  have eq (w : ℝ) (hw : w ∈ F.I) : potential V A P w = -diff S d i N w := by
    rw [diff_eq S hw,neg_sub]
    rfl
  rw [eq x hx,eq y hy] at u
  linarith

end PressureDrift

#print axioms PressureDrift.two_prices
