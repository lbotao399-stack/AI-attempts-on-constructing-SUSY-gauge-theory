import SeaZero.Speed
import SeaZero.Stability

/-! Any retained sigma algebra on the joint record, including one chosen at the positive mass. -/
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

def available (m : MeasurableSpace (SU2 × ℝ)) : ℝ :=
  SeaRecords.visible (edgeLaw r a b) m (polarity a b)

include hm

theorem available_max :
    IsGreatest (magnitudes (bare r) (outgoing (bare r) x i l b) (mateAt (bare r) x l a)
      (record (bare r) x i m)) (available r a b m) := by
  haveI := edge_finite r a b
  have hi := polarity_integrable r a b
  constructor
  · have h := phase_meas (edgeLaw r a b) m (polarity a b)
    have t := fun z => (SeaRecords.phase_unit (edgeLaw r a b) m (polarity a b) z).le
    refine ⟨_,lift_meas (s:=bare r) x i h,fun _ => t _,?_⟩
    change ‖raw (bare r) x i l a b _‖ = _
    rw [edge_norm r x i l a b (h.mono hm le_rfl) t,attain hm hi,Complex.norm_real,
      Real.norm_of_nonneg (visible_nonneg _ _ _)]
    rfl
  · rintro _ ⟨q,hq,bq,rfl⟩
    unfold record at hq
    obtain ⟨v,hv,bv,rfl⟩ := @bounded_factor _ _ m _ _ hq bq
    change ‖raw (bare r) x i l a b _‖ ≤ _
    rw [edge_norm r x i l a b (hv.mono hm le_rfl) bv]
    exact SeaRecords.upper hm hi hv bv

omit hm in
theorem all_records_linear :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ m : MeasurableSpace (SU2 × ℝ),
      m ≤ Prod.instMeasurableSpace →
      |recovered (stage r j) x i l a b m - available r a b m| ≤ grid j * K := by
  obtain ⟨K,hK,t⟩ := disk_linear r a b
  refine ⟨K,hK,?_⟩
  filter_upwards [t] with j h m hm
  have hs := stage_rho r j
  haveI := product_finite hs a b
  haveI := edge_finite r a b
  rw [reduced_best hs x i l a b hm]
  exact visible_dist hm (polarity_int hs a b) (polarity_integrable r a b) h

theorem available_limit :
    Tendsto (fun j => recovered (stage r j) x i l a b m) atTop (𝓝 (available r a b m)) := by
  obtain ⟨K, _, t⟩ := all_records_linear r x i l a b
  have hh : Tendsto (fun j => grid j * K) atTop (𝓝 0) := by simpa using grid_limit.mul_const K
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hh)
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [t] with j hj
    rw [Real.norm_eq_abs]
    exact hj m hm

#print axioms XuGap.SeaZero.available
#print axioms XuGap.SeaZero.available_max
#print axioms XuGap.SeaZero.all_records_linear
#print axioms XuGap.SeaZero.available_limit

end XuGap.SeaZero
