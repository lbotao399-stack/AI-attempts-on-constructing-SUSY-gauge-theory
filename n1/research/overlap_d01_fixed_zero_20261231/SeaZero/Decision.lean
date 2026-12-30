import SeaZero.Observations

/-! A single measurable event attains half the unrestricted recorded magnitude at zero mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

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
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)
include hm

theorem attaining_event :
    ∃ q : Spectator (bare r), Measurable[record (bare r) x i m] q ∧
      (∀ z, q z = 0 ∨ q z = 1) ∧
      ‖raw (bare r) x i l a b q‖ = available r a b m / 2 := by
  haveI := edge_finite r a b
  obtain ⟨q,hq,bq,e⟩ := max_event hm (polarity_integrable r a b) (polarity_real a b)
  rw [edge_centered r a b,norm_zero,add_zero] at e
  refine ⟨_,lift_meas (s:=bare r) x i hq,fun _ => bq _,?_⟩
  rw [edge_norm r x i l a b (hq.mono hm le_rfl) (event_unit bq)]
  exact e

theorem available_positive :
    IsGreatest (positive_scores (bare r) (outgoing (bare r) x i l b) (mateAt (bare r) x l a)
      (record (bare r) x i m)) (available r a b m / 2) := by
  obtain ⟨q,hq,bq,e⟩ := attaining_event r x i l a b hm
  refine ⟨⟨q,hq,fun z => event_interval (bq z),e⟩,?_⟩
  rintro _ ⟨p,hp,bp,rfl⟩
  have t := raw_limit r x i l a b (hp.mono (record_le (s:=bare r) x i hm) le_rfl)
    (fun z => (real_interval (bp z)).2)
  refine le_of_tendsto_of_tendsto' t.norm ((available_limit r x i l a b hm).div_const 2) ?_
  intro j
  exact (positive_best (stage_rho r j) x i l a b hm).2 ⟨p,hp,bp,rfl⟩

#print axioms XuGap.SeaZero.attaining_event
#print axioms XuGap.SeaZero.available_positive

end XuGap.SeaZero
