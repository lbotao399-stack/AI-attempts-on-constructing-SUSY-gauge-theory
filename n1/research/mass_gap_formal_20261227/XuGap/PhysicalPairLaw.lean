import XuGap.PairSaturation
import XuGap.MagneticLaw
import XuGap.VacuumLaw

/-!
# The chiral pair criterion for the actual A and P laws

Only the closed support of each original gauge density enters the
algebraic hypotheses. The singular-set conclusions remain pointwise.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {U : BoxGauge n} {β : ℝ}

theorem magnetic_charged (hU : U ∈ magneticRegion n β) :
    chargedOverlap (magneticOverlap U) where
  charge := magneticOverlap_charge U
  reality := magneticOverlap_reality U
  norm := magneticOverlap_bound hU
  gw := (magneticFrame U).half_gw (magnetic_kernel_gap hU)

theorem physical_charged (hU : U ∈ gaugeRegion n β) :
    chargedOverlap (physicalOverlap U) where
  charge := by simpa only [massiveOverlap_zero] using massiveOverlap_charge U 0
  reality := physicalOverlap_reality U
  norm := by
    simpa only [massiveOverlap_zero, sub_zero] using
      massiveOverlap_bound hU (show (0:ℝ) ≤ 1 by norm_num)
  gw := (physicalFrame U).half_gw (physical_kernel_gap hU)

theorem magneticFlat_pair_zero (hn : Even n) {p q : MajoranaPairs n}
    (hp : validPlusPair p q) : centeredPairPf (magneticOverlap (magneticBox n)) p q = 0 :=
  (magnetic_charged (magneticRegion_flat (β := 0))).centered_regular hn hp (magneticFlat_det n)

theorem physicalFree_pair_zero (hn : Even n) {p q : MajoranaPairs n}
    (hp : validPlusPair p q) : centeredPairPf (physicalOverlap (1 : BoxGauge n)) p q = 0 :=
  (physical_charged (gaugeRegion_one (β := 0))).centered_regular hn hp (physicalOverlap_free_det n)

theorem pairPf_continuous (p q : MajoranaPairs n) :
    Continuous (fun D : CBlock (FullSlot n) => centeredPairPf D p q) := by
  have hd (r : MajoranaPairs n → ℝ) :
      Continuous (fun D : CBlock (FullSlot n) => dressedPf D r) :=
    chargePf_continuous.comp (continuous_const.add
      ((continuous_const.mul (continuous_id.sub continuous_const)).mul continuous_const))
  exact (((hd _).sub (hd _)).sub (hd _)).add chargePf_continuous

end XuGap

#print axioms XuGap.magnetic_charged
#print axioms XuGap.physical_charged
#print axioms XuGap.magneticFlat_pair_zero
#print axioms XuGap.physicalFree_pair_zero
#print axioms XuGap.pairPf_continuous
