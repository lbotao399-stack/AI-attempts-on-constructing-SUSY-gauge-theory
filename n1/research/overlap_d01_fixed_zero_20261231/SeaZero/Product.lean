import SeaZero.Heights

/-! The law on the open edge and the recorded height. Use the raw Haar normalization also at mass zero. -/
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
variable (r : FixedRegulator) (a b : Fin 3)
open SeaEndpoint

def edgeLaw : Measure (SU2 × ℝ) := (coloured a b).prod (endpoint r)

theorem edge_finite : IsFiniteMeasure (edgeLaw r a b) := by
  haveI := endpoint_finite r
  haveI := coloured_finite a b
  unfold edgeLaw
  infer_instance

theorem edge_total : (edgeLaw r a b).real Set.univ = strength r / 2 := by
  haveI := endpoint_finite r
  haveI := coloured_finite a b
  rw [Measure.real,edgeLaw,← Set.univ_prod_univ,Measure.prod_prod,coloured_mass,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
  unfold strength Measure.real
  ring

theorem edge_limit {g : Test} (hg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) :
    Tendsto (fun j => ∫ z, g z ∂productLaw (stage r j) a b) atTop
      (𝓝 (∫ z, g z ∂edgeLaw r a b)) := by
  haveI := coloured_finite a b
  let h (c : ℝ) := ∫ u, g (u,c) ∂coloured a b
  have hm : Measurable h := (hg.stronglyMeasurable.integral_prod_left'
    (μ:=coloured a b)).measurable
  have hb (c : ℝ) : ‖h c‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun u => bg (u,c)))).trans ?_
    rw [Measure.real,coloured_mass,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have e (ν : Measure ℝ) [IsFiniteMeasure ν] :
      (∫ z, g z ∂(coloured a b).prod ν) = ∫ c, h c ∂ν :=
    integral_prod_symm g (disk_integrable hg bg)
  haveI := endpoint_finite r
  haveI (j : ℕ) : IsFiniteMeasure (law (stage r j)) := finite_law (stage_rho r j)
  simp_rw [productLaw,edgeLaw,e]
  exact integral_limit r hm hb

theorem edge_centered : (∫ z, polarity a b z ∂edgeLaw r a b) = 0 := by
  have e := edge_limit r a b (polarity_meas a b) (fun z => (polarity_unit a b z).le)
  simp_rw [fun j => sign_balanced (stage_rho r j) a b] at e
  exact tendsto_nhds_unique e tendsto_const_nhds

theorem polarity_integrable : Integrable (polarity a b) (edgeLaw r a b) := by
  haveI := edge_finite r a b
  exact disk_integrable (polarity_meas a b) (fun z => (polarity_unit a b z).le)

#print axioms XuGap.SeaZero.edgeLaw
#print axioms XuGap.SeaZero.edge_finite
#print axioms XuGap.SeaZero.edge_total
#print axioms XuGap.SeaZero.edge_limit
#print axioms XuGap.SeaZero.edge_centered
#print axioms XuGap.SeaZero.polarity_integrable

end XuGap.SeaZero
