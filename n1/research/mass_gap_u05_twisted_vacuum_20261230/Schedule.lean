import TwistedVacuum.Full
import LatticeDag.Energy.Family

/-! The actual family supplies the geometry and the nonnegative bare coupling. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap LatticeDag.Energy
variable {fam : CouplingFamily}

theorem boxes (tr : Trajectory) (i : ℕ) : ∀ᶠ N in atTop, EvenBox (tr.size i N) := by
  have hp : 0 < tr.side i := by
    rw [← tr.lattice_side i 0]
    have hl := (tr.lattice i 0).lower
    exact mul_pos (by exact_mod_cast (show 0 < (tr.lattice i 0).n by omega)) (tr.a_pos 0)
  filter_upwards [tr.a_lim.eventually (gt_mem_nhds (show 0 < tr.side i / 4 by positivity))]
    with N h
  constructor
  · by_contra! hf
    have h' : ((tr.lattice i N).n : ℝ) < 4 := by exact_mod_cast hf
    linarith [mul_lt_mul_of_pos_right h' (tr.a_pos N),tr.lattice_side i N]
  · obtain ⟨k,hk⟩ := (tr.lattice i N).even
    change 2 * ((tr.lattice i N).n / 2) = _
    unfold Trajectory.size
    omega

structure Schedule where
  u : ℕ → ℝ
  m : ℕ → ℝ
  nonneg : ∀ N, 0 ≤ u N

def Schedule.A (p : Schedule) (tr : Trajectory) (i N : ℕ) : ℝ :=
  heatA (tr.size i N) (tr.β i N) (p.u N) (p.m N)

def Schedule.P (p : Schedule) (tr : Trajectory) (i N : ℕ) : ℝ :=
  heatP (tr.size i N) (tr.β i N) (p.u N) (p.m N)

theorem scheduled_bound (p : Schedule) (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, |p.P tr i N| ≤ p.A tr i N := by
  filter_upwards [boxes tr i] with N hn
  exact thermal_bound hn (tr.β_nonneg i N) (p.nonneg N) (p.m N)

#print axioms TwistedVacuum.boxes
#print axioms TwistedVacuum.Schedule
#print axioms TwistedVacuum.Schedule.A
#print axioms TwistedVacuum.Schedule.P
#print axioms TwistedVacuum.scheduled_bound

end TwistedVacuum
end
