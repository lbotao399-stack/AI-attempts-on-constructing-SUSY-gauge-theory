import SeaRatio.Edge

/-! Exact sign sufficiency descends from one strictly positive sea mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
  {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include ht hu

theorem mistake_range (q : Test) :
    (1 - increment r 0 t) * lost r a b q ≤ mistakes (tuned r t ht hu) a b q ∧
    mistakes (tuned r t ht hu) a b q ≤ (1 - increment r 0 t) * lost r a b q +
      increment r 0 t * (ceiling / 2) := by
  have p := pair_control r a b ht hu
  haveI := product_finite (tuned_rho r t ht hu) a b
  haveI := edge_finite r a b
  haveI := excess_finite (edgeLaw r a b) (productLaw (tuned r t ht hu) a b) (increment r 0 t)
  let E := {z | q z ≠ SeaFilter.polarity a b z}
  have e := excess_event p E
  have l := e ▸ (show 0 ≤ (excessLaw (edgeLaw r a b) (productLaw (tuned r t ht hu) a b)
    (increment r 0 t)).real E from measureReal_nonneg)
  have u := measureReal_mono (μ:=excessLaw (edgeLaw r a b) (productLaw (tuned r t ht hu) a b)
    (increment r 0 t)) (Set.subset_univ E)
  rw [e,excess_event p Set.univ] at u
  exact ⟨sub_nonneg.mp l, sub_le_iff_le_add'.mp (u.trans p.cost)⟩

theorem perfect_predictor {q : Test}
    (he : q =ᵐ[productLaw (tuned r t ht hu) a b] SeaFilter.polarity a b) :
    q =ᵐ[edgeLaw r a b] SeaFilter.polarity a b := by
  apply (lost_null r a b).mp
  have p := (mistake_range r a b ht hu q).1
  have z : mistakes (tuned r t ht hu) a b q = 0 := by
    haveI := product_finite (tuned_rho r t ht hu) a b
    rwa [mistakes,measureReal_eq_zero_iff,← ae_iff]
  have d := sub_pos.mpr (fraction_range r le_rfl ht.le hu).2
  exact le_antisymm (nonpos_of_mul_nonpos_right (p.trans_eq z) d) measureReal_nonneg

theorem record_suffices {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)
    (full : recovered (tuned r t ht hu) x i l a b m = amplitude (tuned r t ht hu) / 2) :
    available r a b m = strength r / 2 := by
  obtain ⟨q,hq,bq,he⟩ := (exact_iff (tuned_rho r t ht hu) x i l a b hm).mp full
  exact (perfect r a b hm).mpr ⟨q,hq,bq,perfect_predictor r a b ht hu he⟩

#print axioms XuGap.SeaRatio.mistake_range
#print axioms XuGap.SeaRatio.perfect_predictor
#print axioms XuGap.SeaRatio.record_suffices

end XuGap.SeaRatio
