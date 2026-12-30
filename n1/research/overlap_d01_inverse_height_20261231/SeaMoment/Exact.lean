import SeaMoment.Witness

/-! The exact common-divisor norm on each window, for all bounded tests of the link and height. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaEndpoint
variable (r : FixedRegulator) (p : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

include ht hu
theorem positive_gate_mass (E : Set ℝ) :
    (productLaw (tuned r t ht hu) a b).real (Set.univ ×ˢ E) =
      (readings r t).real E / 2 := by
  haveI := readings_finite r t
  haveI := coloured_finite a b
  rw [← coloured_pos,Measure.real,colouredReadings,Measure.prod_prod,coloured_mass,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),Measure.real]
  ring

theorem original_bound {E : Set ℝ} (he : MeasurableSet E)
    {φ : Test} (hφ : onWindow E φ) :
    liftCost r p i l a b ht hu φ ≤ gapOf r t E := by
  haveI := product_finite (tuned_rho r t ht hu) a b
  haveI := edge_finite r a b
  have h := common_bound (pair_control r a b ht hu)
    (div_pos (vol_positive r ht.le hu) (volume_pos r))
    (fraction_identity r le_rfl ht.le hu)
    (hφ.1.mul (polarity_meas a b))
    (fun z => by rw [norm_mul,polarity_unit,mul_one]; exact hφ.2.1 z)
    (MeasurableSet.univ.prod he)
    (fun z hz => by rw [hφ.2.2 z (fun h => hz ⟨Set.mem_univ _,h⟩),zero_mul])
  rw [lift_identity r p i l a b ht hu hφ.1 hφ.2.1]
  rw [positive_gate_mass,gate_mass] at h
  unfold gapOf
  linarith only [h]

theorem original_exact {E : Set ℝ} (he : MeasurableSet E) :
    liftCost r p i l a b ht hu (bestGate a b E) = gapOf r t E := by
  have m := bestGate_valid a b he
  haveI := product_finite (tuned_rho r t ht hu) a b
  haveI := edge_finite r a b
  rw [lift_identity r p i l a b ht hu m.1 m.2.1,gate_identity,
    indicator_value _ (MeasurableSet.univ.prod he),indicator_value _ (MeasurableSet.univ.prod he),
    positive_gate_mass,gate_mass,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    ← mul_div_assoc,← sub_div]
  exact Real.norm_of_nonneg (gap_nonneg r ht hu he)

#print axioms XuGap.SeaMoment.positive_gate_mass
#print axioms XuGap.SeaMoment.original_bound
#print axioms XuGap.SeaMoment.original_exact

end XuGap.SeaMoment
