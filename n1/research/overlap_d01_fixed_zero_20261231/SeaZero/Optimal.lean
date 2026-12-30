import SeaZero.Loss

/-! The least sign error for any reported subalgebra and the exact criterion for zero error. -/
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

theorem least_loss : IsLeast (errors r a b m) (optimum r a b m) := by
  haveI := edge_finite r a b
  have hi := polarity_integrable r a b
  constructor
  · have hp := phase_meas (edgeLaw r a b) m (polarity a b)
    have bp := aligned_sign (edgeLaw r a b) m (polarity_real a b)
    refine ⟨_,hp,bp,?_⟩
    have t := binary_value r a b (hp.mono hm le_rfl) bp
    rw [attain hm hi,Complex.ofReal_inj] at t
    unfold optimum available
    linarith only [t]
  · rintro _ ⟨q,hq,bq,rfl⟩
    have t := (Complex.re_le_norm _).trans
      (SeaRecords.upper hm hi hq (fun z => (binary_unit bq z).le))
    rw [binary_value r a b (hq.mono hm le_rfl) bq,Complex.ofReal_re] at t
    unfold optimum available
    linarith only [t]

theorem ceiling : available r a b m ≤ strength r / 2 := by
  obtain ⟨_,_,_,h⟩ := (least_loss r a b hm).1
  have t : 0 ≤ optimum r a b m := by
    rw [← h]
    exact measureReal_nonneg
  unfold optimum at t
  linarith only [t]

theorem perfect :
    available r a b m = strength r / 2 ↔
      ∃ q : Test, Measurable[m] q ∧ binary q ∧ q =ᵐ[edgeLaw r a b] polarity a b := by
  have h := least_loss r a b hm
  constructor
  · intro e
    obtain ⟨q,hq,bq,t⟩ := h.1
    rw [optimum,e,sub_self,zero_div] at t
    exact ⟨q,hq,bq,(lost_null r a b).mp t⟩
  · rintro ⟨q,hq,bq,e⟩
    have t := h.2 (show 0 ∈ errors r a b m from ⟨q,hq,bq,(lost_null r a b).mpr e⟩)
    unfold optimum at t
    linarith only [t,ceiling r a b hm]

theorem one_bit (h : Measurable[m] (polarity a b)) :
    IsGreatest (magnitudes (bare r) (outgoing (bare r) x i l b) (mateAt (bare r) x l a)
      (record (bare r) x i m)) (strength r / 2) ∧
    IsGreatest (positive_scores (bare r) (outgoing (bare r) x i l b) (mateAt (bare r) x l a)
      (record (bare r) x i m)) (strength r / 4) := by
  have e := (perfect r a b hm).mpr ⟨_,h,two_values a b,Filter.EventuallyEq.rfl⟩
  have t := available_positive r x i l a b hm
  rw [e,show strength r / 2 / 2 = strength r / 4 by ring] at t
  exact ⟨e ▸ available_max r x i l a b hm,t⟩

#print axioms XuGap.SeaZero.least_loss
#print axioms XuGap.SeaZero.ceiling
#print axioms XuGap.SeaZero.perfect
#print axioms XuGap.SeaZero.one_bit

end XuGap.SeaZero
