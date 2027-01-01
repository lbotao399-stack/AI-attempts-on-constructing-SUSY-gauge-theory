import SeaRatio.Colour

/-! The original bare row pair, with its actual path, sign and spectator. -/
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

theorem pair_control :
    Control (edgeLaw r a b) (productLaw (tuned r t ht hu) a b)
      (increment r 0 t) (ceiling / 2) := by
  rw [← coloured_zero,← coloured_pos r a b ht hu]
  exact joint_control r a b le_rfl ht.le hu

theorem signed_test {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    ‖(∫ z, φ z * SeaFilter.polarity a b z ∂productLaw (tuned r t ht hu) a b) -
      (∫ z, φ z * SeaFilter.polarity a b z ∂edgeLaw r a b)‖ ≤ increment r 0 t * ceiling := by
  rw [← coloured_zero,← coloured_pos r a b ht hu]
  apply joint_test r a b le_rfl ht.le hu (hφ.mul (polarity_meas a b))
  intro z
  rw [norm_mul,polarity_unit,mul_one]
  exact bφ z

theorem original_pair {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    ‖raw (tuned r t ht hu) x i l a b (φ ∘ jointReport (s:=bare r) (.edge x i)) -
      raw (bare r) x i l a b (φ ∘ jointReport (s:=bare r) (.edge x i))‖ ≤
        increment r 0 t * ceiling := by
  have e := signed_test r a b ht hu hφ bφ
  have he := (joint (tuned_rho r t ht hu) x i l a b).2.2.2 φ hφ bφ
  change -(coefficient (s:=bare r) x i l * raw (tuned r t ht hu) x i l a b
    (φ ∘ jointReport (s:=bare r) (.edge x i))) = _ at he
  rw [← he,← edge_formula r x i l a b hφ bφ,neg_sub_neg,← mul_sub,norm_mul,
    coefficient_unit,one_mul,norm_sub_rev] at e
  exact e

theorem best_difference {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace) :
    |recovered (tuned r t ht hu) x i l a b m - available r a b m| ≤ increment r 0 t * ceiling := by
  have hs := tuned_rho r t ht hu
  haveI := product_finite hs a b
  haveI := edge_finite r a b
  rw [reduced_best hs x i l a b hm]
  exact visible_dist hm (polarity_int hs a b) (polarity_integrable r a b)
    (fun _ hφ bφ => signed_test r a b ht hu hφ bφ)

#print axioms XuGap.SeaRatio.pair_control
#print axioms XuGap.SeaRatio.signed_test
#print axioms XuGap.SeaRatio.original_pair
#print axioms XuGap.SeaRatio.best_difference

end XuGap.SeaRatio
