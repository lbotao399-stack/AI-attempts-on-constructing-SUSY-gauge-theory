import SeaZero.Blind
import SeaZero.Channel
import SeaZero.Uniform

/-! The same strict zero-mass law represents every neighbouring label, with the original denominator. -/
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
theorem height_resolution :
    0 < (bare r).Z.re ∧ (bare r).Z = actualU1VacuumDenominator r ∧
    IsFiniteMeasure (endpoint r) ∧ SeaHopping.rate r.geometry.n / 8 ≤ strength r ∧
    (∀ᵐ c ∂endpoint r, c ∈ Set.Ioo (0:ℝ) 1) ∧
    retained r.geometry.n / 8 ≤ (endpoint r).real middle ∧
    ∀ v : ℝ → ℂ, Measurable v → (∀ c, ‖v c‖ ≤ 1) →
      -(coefficient (s:=bare r) x i l * hit (bare r) x i l a v) = ∫ c, v c ∂endpoint r :=
  ⟨bare_pos r,bare_Z r,endpoint_finite r,strength_lower r,endpoint_support r,
    endpoint_middle r,fun _ hv bv => endpoint_read r x i l a hv bv⟩

theorem joint_resolution :
    IsFiniteMeasure (edgeLaw r a b) ∧
    (edgeLaw r a b).real Set.univ = strength r / 2 ∧
    (∫ z, polarity a b z ∂edgeLaw r a b) = 0 ∧
    ∀ φ : Test, Measurable[Prod.instMeasurableSpace] φ → (∀ z, ‖φ z‖ ≤ 1) →
      -(coefficient (s:=bare r) x i l * raw (bare r) x i l a b
        (φ ∘ jointReport (s:=bare r) (.edge x i))) =
        ∫ z, φ z * polarity a b z ∂edgeLaw r a b :=
  ⟨edge_finite r a b,edge_total r a b,edge_centered r a b,
    fun _ hφ bφ => edge_formula r x i l a b hφ bφ⟩

include hm in
theorem record_resolution :
    let f := outgoing (bare r) x i l b
    let g := mateAt (bare r) x l a
    let d := record (bare r) x i m
    IsLeast (errors r a b m) (optimum r a b m) ∧
    IsGreatest (magnitudes (bare r) f g d) (available r a b m) ∧
    IsGreatest (positive_scores (bare r) f g d) (available r a b m / 2) ∧
    (available r a b m = strength r / 2 ↔
      ∃ q : Test, Measurable[m] q ∧ binary q ∧ q =ᵐ[edgeLaw r a b] polarity a b) :=
  ⟨least_loss r a b hm,available_max r x i l a b hm,available_positive r x i l a b hm,
    perfect r a b hm⟩

#print axioms XuGap.SeaZero.height_resolution
#print axioms XuGap.SeaZero.joint_resolution
#print axioms XuGap.SeaZero.record_resolution

end XuGap.SeaZero
