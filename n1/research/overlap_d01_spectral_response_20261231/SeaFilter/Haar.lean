import SeaFilter.Marginal

/-! Weight endpoint Haar by the absolute adjoint entry and pair it with the positive height measure. -/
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

open scoped ENNReal
open SeaEndpoint
variable (a b : Fin 3)

def coloured : Measure SU2 :=
  gaugeHaar.withDensity (fun u => ENNReal.ofReal |channel a b u|)

def productLaw (s : ActualU1ResidualStage) (a b : Fin 3) : Measure (SU2 × ℝ) :=
  (coloured a b).prod (law s)

def polarity (z : SU2 × ℝ) : ℂ := (side a b z.1 : ℂ)

theorem coloured_mass : coloured a b Set.univ = ENNReal.ofReal (1/2) := by
  rw [coloured,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,← abs_moment a b,
    firstAbs,ofReal_integral_eq_lintegral_ofReal (cont_int (channel_cont a b).abs)
      (Filter.Eventually.of_forall fun u => abs_nonneg _)]

theorem coloured_finite : IsFiniteMeasure (coloured a b) :=
  ⟨by rw [coloured_mass]; exact ENNReal.ofReal_lt_top⟩

theorem polarity_meas : Measurable (polarity a b) :=
  Complex.continuous_ofReal.measurable.comp ((side_meas a b).comp measurable_fst)

theorem two_values (z : SU2 × ℝ) : polarity a b z = 1 ∨ polarity a b z = -1 := by
  unfold polarity side
  split <;> simp

theorem polarity_unit (z : SU2 × ℝ) : ‖polarity a b z‖ = 1 := by
  rcases two_values a b z with h|h <;> simp [h]

theorem colour_sign (u : SU2) : |channel a b u| * side a b u = channel a b u := by
  unfold side
  split
  · rename_i h
    simp [abs_of_neg h]
  · rename_i h
    simp [abs_of_nonneg (le_of_not_gt h)]

include hs

theorem product_finite : IsFiniteMeasure (productLaw s a b) := by
  haveI := coloured_finite a b
  haveI := finite_law hs
  unfold productLaw
  infer_instance

theorem product_mass : (productLaw s a b).real Set.univ = amplitude s / 2 := by
  haveI := coloured_finite a b
  haveI := finite_law hs
  rw [Measure.real,productLaw,← Set.univ_prod_univ,Measure.prod_prod,coloured_mass,mass_univ hs,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (amplitude_pos hs).le]
  ring

#print axioms XuGap.SeaFilter.coloured
#print axioms XuGap.SeaFilter.productLaw
#print axioms XuGap.SeaFilter.polarity
#print axioms XuGap.SeaFilter.coloured_mass
#print axioms XuGap.SeaFilter.coloured_finite
#print axioms XuGap.SeaFilter.polarity_meas
#print axioms XuGap.SeaFilter.two_values
#print axioms XuGap.SeaFilter.polarity_unit
#print axioms XuGap.SeaFilter.colour_sign
#print axioms XuGap.SeaFilter.product_finite
#print axioms XuGap.SeaFilter.product_mass

end XuGap.SeaFilter
