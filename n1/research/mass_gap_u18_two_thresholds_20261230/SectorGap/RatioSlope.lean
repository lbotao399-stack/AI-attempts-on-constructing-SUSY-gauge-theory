import ChargeCalibration.LatticeEnergy
import SectorGap.BoxTranslation

/-!
# A finite, unsubtracted log-ratio measurement

On a positive interval the derivative of this reading is the
negative of the actual lattice energy. Only the real ensembles occur
in the two endpoint values. Both endpoints may depend on the cutoff.
-/

noncomputable section
open Filter Set LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.RatioTest
open BareRunning ZeroGrid FromMoments

def reading (f : CouplingFamily) (i N : ℕ) (x : ℝ) :=
  (3 / (4 * Real.pi^2)) * Real.log (Listing.rawRatio f i N x) / vol f i

variable {s : Schedule} {i N : ℕ} {x a b : ℝ}

theorem derivative (hx : 0 < x) (h : 0 < Listing.rawRatio s.family i N x) :
    HasDerivAt (reading s.family i N) (-energy (s.family.tr x) i N) x := by
  have t := ratio_derivative _ _ (positive_plain s.family x i N).ne'
  have d : HasDerivAt (Listing.rawRatio s.family i N)
      (-sample (s.family.tr x) i N) x := by
    have r : HasDerivAt (fun y : ℝ => (s.family.tr y).β i N) 1 x := by
      refine ((hasDerivAt_id x).const_add (s.base N)).congr_of_eventuallyEq ?_
      filter_upwards [Ici_mem_nhds hx] with y hy
      exact s.at_real i N hy
    have u := t.comp x r
    rw [mul_one] at u
    exact u
  have u := ((d.log h.ne').const_mul (3 / (4 * Real.pi^2))).div_const (vol s.family i)
  rw [neg_div,mul_neg,neg_div] at u
  rw [finite_energy]
  exact u

theorem between (ha : 0 < a) (lt : a < b)
    (h : ∀ y ∈ Icc a b, 0 < Listing.rawRatio s.family i N y) :
    ∃ y ∈ Ioo a b, -energy (s.family.tr y) i N =
      (reading s.family i N b - reading s.family i N a) / (b-a) := by
  have d (x : ℝ) (hx : x ∈ Icc a b) :=
    derivative (ha.trans_le hx.1) (h x hx)
  exact exists_hasDerivAt_eq_slope (reading s.family i N)
    (fun y => -energy (s.family.tr y) i N) lt
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => d z (Ioo_subset_Icc_self hz))

end SectorGap.RatioTest

#print axioms SectorGap.RatioTest.derivative
#print axioms SectorGap.RatioTest.between
