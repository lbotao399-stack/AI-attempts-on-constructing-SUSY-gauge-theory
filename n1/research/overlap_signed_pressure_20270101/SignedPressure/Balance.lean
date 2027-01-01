import SignedPressure.Negative
import SignedPressure.Ticket

/-! Under the sign on the very same light weights, the upper bound on the signed pressure already controls its absolute integral. No normalizing operation is applied to an integrated partition function. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem abs_bound {I : Set ℝ} (f : ℝ → ℝ) (a : IntegrableOn f I) :
    (∫ x in I, |f x|) = (∫ x in I, f x) + 2*(∫ x in I, max (-f x) 0) := by
  have b : IntegrableOn (fun x => max (-f x) 0) I := a.neg.pos_part
  rw [← integral_const_mul,← integral_add a (b.const_mul (2:ℝ))]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change |f x| = f x + 2 * max (-f x) 0
    by_cases p : 0 ≤ f x
    · rw [abs_of_nonneg p,max_eq_right (neg_nonpos.mpr p)]
      ring
    rw [abs_of_neg (lt_of_not_ge p),max_eq_left (neg_nonneg.mpr (le_of_not_ge p))]
    ring

theorem mean_absolute (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (links : Narrow F l K C)
    (w : Light (vol S (l*K)) u) (sign : AtScaleSign S (l*K) C u)
    (m : Mean S (l*K) C) : Absolute S (l*K) C := by
  have g := negative_mean lat hK hc width size low links
    (ticket_mean hc width size low (m 1 one_pos)) w sign
  intro ε p
  have h : 0 < ε/3 := by positivity
  filter_upwards [m _ h,g _ h] with i k q
  filter_upwards [k,q] with N y t
  rw [abs_bound _ (diff_int size hc width _ i N)]
  linarith

theorem absolute_mean (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (size : PartitionSize S)
    (p : Absolute S d C) : Mean S d C := by
  intro ε h
  filter_upwards [p ε h] with i k
  filter_upwards [k] with N y
  have t := diff_int size hc width d i N
  exact (integral_mono t t.abs (fun x => le_abs_self _)).trans y

end SignedPressure

#print axioms SignedPressure.abs_bound
#print axioms SignedPressure.mean_absolute
#print axioms SignedPressure.absolute_mean
