import PressureDrift.Slack
import PressureDrift.Rate

/-! Use the matched bare lattice with its own macroscopic volume. The trial displacement follows from exactly the older trial test. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

universe u v

def Displaced (F : CouplingFamily) (d K : ℕ) (C α : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ x ∈ Icc (F.lo+C) (F.lo+3*C+α),
    ∃ y ∈ Icc (x-C) (x-α), (F.tr x).β ((i+1)*d) N = (F.tr y).β (i*d) (N+K)

theorem from_trials {κ : ℝ} (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (r : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ReadPair.{u,v} (strip F hc width) κ C (l*K) K i N) :
    Narrow F l K C ∧ Displaced F (l*K) K C (C/400) := by
  refine ⟨of_pair hc width r,?_⟩
  unfold Displaced
  filter_upwards [r] with i hi
  filter_upwards [hi] with N hN
  obtain ⟨a,b,p,q,t⟩ := hN
  exact fun _ hx => sample_lower a b p q hc t hx

theorem box_change (lat : Lattices F j l) (S : Disk F) {x y : ℝ} (i N : ℕ)
    (h : (F.tr x).β ((i+1)*(l*K)) N = (F.tr y).β (i*(l*K)) (N+K)) :
    diff S (l*K) i (N+K) y = ((3:ℝ)^(l*K))^4 * diff S (l*K) (i+1) N x := by
  have eq : ZP F x ((i+1)*(l*K)) N / ZA F x ((i+1)*(l*K)) N =
      ZP F y (i*(l*K)) (N+K) / ZA F y (i*(l*K)) (N+K) := by
    rw [← raw_identity,← raw_identity,h,ratio_congr (size_common F x F.lo _ _),
      ratio_congr (size_common F y F.lo _ _),Nat.succ_mul,ratio_congr (TrialShift.sites lat _ _)]
  have v : vol S (l*K) (i+1) = ((3:ℝ)^(l*K))^4 * vol S (l*K) i := by
    unfold vol
    rw [volume_pow lat,volume_pow lat,Nat.succ_mul,pow_add,mul_pow,mul_comm]
  rw [diff,diff,eq,v,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]

end PressureDrift

#print axioms PressureDrift.from_trials
#print axioms PressureDrift.box_change
