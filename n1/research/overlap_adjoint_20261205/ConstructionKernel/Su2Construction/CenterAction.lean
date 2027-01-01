import Su2Construction.CenterLift
import Su2Construction.Cochain
import XuGap.WardHaar

/-! An exact one-form gauge change on the original product Haar space.
The transformed rows and scalar test include their full link dependence. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

theorem center_pair (b c : ZMod 2) (X Y : Mat2) :
    fundamental (centerElement b) * X * (fundamental (centerElement c) * Y) =
    fundamental (centerElement (b+c)) * (X*Y) := by
  rw [center_add,fund_mul,mul_assoc,(center_commute c X).symm.left_comm,mul_assoc]

theorem center_inverse (b : ZMod 2) (X : Mat2) :
    star (fundamental (centerElement b) * X) = fundamental (centerElement (-b)) * star X := by
  rw [star_mul,center_star,ZMod.neg_eq_self_mod_two,(center_commute b (star X)).eq]

variable {n : ℕ} [NeZero n] (B : Site n → Fin 4 → Fin 4 → ZMod 2)
  (η : Link n → ZMod 2) (U : Config n)

theorem lift_plaquette (x : Site n) (μ ν : Fin 4) :
    plaquette (centerLift η * U) x μ ν =
      fundamental (centerElement (coboundary η x μ ν)) * plaquette U x μ ν := by
  simp only [plaquette,Pi.mul_apply,centerLift,fund_mul,center_inverse,center_pair,
    coboundary,sub_eq_add_neg]

theorem lift_corrected (x : Site n) (μ ν : Fin 4) :
    corrected (B + coboundary η) (centerLift η * U) x μ ν = corrected B U x μ ν := by
  simp only [corrected,Pi.add_apply,lift_plaquette,center_add,fund_mul]
  rw [mul_assoc,← mul_assoc (fundamental (centerElement (coboundary η x μ ν))),
    ← fund_mul,center_square,show fundamental 1 = 1 from rfl,one_mul]

theorem lift_weight (β : ℝ) :
    backgroundWeight β (B + coboundary η) (centerLift η * U) = backgroundWeight β B U := by
  simp only [backgroundWeight,lift_corrected]

theorem zero_weight (β : ℝ) : backgroundWeight β 0 U = gaugeDensity β U := by
  simp only [backgroundWeight,gaugeDensity,corrected,Pi.zero_apply,center_zero,
    show fundamental 1 = 1 from rfl,one_mul]

theorem lift_source (β m : ℝ) {k : ℕ} (f : Config n → Fin k → Slot n → ℂ)
    (c : Config n → ℂ) :
    backgroundSource β m (B + coboundary η) (fun V => f (centerLift η * V))
      (fun V => c (centerLift η * V)) = backgroundSource β m B f c := by
  unfold backgroundSource
  rw [← Measured.translate_links _ (centerLift η)]
  simp only [lift_involutive,lift_weight,lift_word]

theorem zero_source (r : FixedRegulator) (m : ℝ) (q : ActualU1FiniteSourceRequest r)
    (c : r.gaugeConfig → ℂ) :
    backgroundSource r.beta m 0 q.rows c / denominator (n := r.geometry.n) r.beta m = measured r m q c Set.univ := by
  simp only [backgroundSource,zero_weight,measured,setIntegral_univ,coefficient,
    ← mul_div_assoc,integral_div]

end XuGap.Su2Construction
end
