import SeaFilter.Records

/-! For every compressed record a zero-one event attains exactly one half of the signed optimum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable (x : Site s.reference.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)

include hs in
theorem sign_balanced : (∫ z, polarity a b z ∂productLaw s a b) = 0 := by
  let y : Site s.reference.geometry.n := (0,0,0,0)
  have e := joint_formula hs y 0 0 a b (φ:=fun _ => 1) measurable_const (fun _ => by simp)
  simp only [evaluate,one_mul,Function.comp_def,value_const hs] at e
  change -(_ * physical s (readRow s (advance y 0,otherSpin 0 0,b))
    (readRow s (y,0,a))) = _ at e
  rw [no_tag hs _ _ _ _ (edge_open s.reference.geometry.lower y 0),mul_zero,neg_zero] at e
  exact e.symm

theorem polarity_real (z : SU2 × ℝ) : conj (polarity a b z) = polarity a b z :=
  Complex.conj_ofReal _

include hs hm

theorem optimal_bit :
    ∃ q : Spectator s, Measurable[record s x i m] q ∧ (∀ z, q z = 0 ∨ q z = 1) ∧
      ‖value s (outgoing s x i l b) (mateAt s x l a) q‖ = recovered s x i l a b m / 2 := by
  haveI := product_finite hs a b
  obtain ⟨q,hq,bq,e⟩ := max_event hm (polarity_int hs a b) (polarity_real a b)
  rw [sign_balanced hs,norm_zero,add_zero,← reduced_best hs x i l a b hm] at e
  refine ⟨_,lift_meas x i hq,fun _ => bq _,?_⟩
  rw [reduced_norm hs x i l a b hm hq (event_unit bq)]
  exact e

theorem positive_best :
    IsGreatest (positive_scores s (outgoing s x i l b) (mateAt s x l a) (record s x i m))
      (recovered s x i l a b m / 2) := by
  obtain ⟨q,hq,bq,eq⟩ := optimal_bit hs x i l a b hm
  refine ⟨⟨q,hq,fun z => event_interval (bq z),eq⟩,?_⟩
  rintro _ ⟨r,hr,bt,rfl⟩
  have t := interval_bound hs (read_control (advance x i,otherSpin i l,b))
    (paired_control (read_control (x,l,a))) (record_le x i hm) hr bt
  change ‖_‖ ≤ (recovered s x i l a b m +
    ‖physical s (outgoing s x i l b) (readRow s (x,l,a))‖) / 2 at t
  rw [outgoing,no_tag hs _ _ _ _ (edge_open s.reference.geometry.lower x i),
    norm_zero,add_zero] at t
  exact t

#print axioms XuGap.SeaFilter.sign_balanced
#print axioms XuGap.SeaFilter.polarity_real
#print axioms XuGap.SeaFilter.optimal_bit
#print axioms XuGap.SeaFilter.positive_best

end XuGap.SeaFilter
