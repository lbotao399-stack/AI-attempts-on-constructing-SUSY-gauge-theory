import ExactContacts.ThermalCost

/-!
# Uniform stability against bounded test functions on the full complex window
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {ε : ℝ}

theorem variation (s : 0 ≤ β-h) (p : 0 ≤ h) (v : 0 < ε) (e : ε ≤ 1)
    (a : 32*l.change β h ≤ ε^2) {z : ℂ} (u : ‖z‖ ≤ h/2) :
    (∫ U, ‖l.multiplier β z U-1‖ * l.W β U ∂linkMeasure n) ≤ ε*l.Z β := by
  have q : l.change β h ≤ 1/2 := by nlinarith only [a,e,v]
  let f := fun U => ‖l.multiplier β z U-1‖
  have d : Continuous f := ((l.multiplier_cont β z).sub continuous_const).norm
  have i := l.test_int β d
  have j := l.test_int β (d.pow 2)
  have t := (l.complex_change s p q u).trans (mul_le_mul_of_nonneg_right a
    (show 0 ≤ l.Z β from integral_nonneg (l.nn β)))
  have b := integral_mono (i.const_mul (2*ε)) (j.add ((l.integrable β).const_mul (ε^2)))
    (fun U => show 2*ε*(f U*l.W β U) ≤ f U^2*l.W β U + ε^2*l.W β U from by
      rw [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (f U - ε)]) (l.nn β U))
  simp only [Pi.add_apply] at b
  rw [integral_add j ((l.integrable β).const_mul _),integral_const_mul,integral_const_mul] at b
  apply le_of_mul_le_mul_left _ v
  unfold f at b
  unfold Z at *
  linarith only [b,t]

def reading (β : ℝ) (z : ℂ) (F : Config n → ℂ) :=
  ∫ U, F U * l.multiplier β z U * (l.W β U : ℂ) ∂linkMeasure n

theorem reading_int (β : ℝ) (z : ℂ) {F : Config n → ℂ} (g : Continuous F) :
    Integrable (fun U => F U * l.multiplier β z U * (l.W β U : ℂ)) (linkMeasure n) :=
  ((g.mul (l.multiplier_cont β z)).mul (Complex.continuous_ofReal.comp
    (l.cont β))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem test_change (s : 0 ≤ β-h) (p : 0 ≤ h) (v : 0 < ε) (e : ε ≤ 1)
    (a : 32*l.change β h ≤ ε^2) {z : ℂ} (u : ‖z‖ ≤ h/2)
    {F : Config n → ℂ} (g : Continuous F) (b : ∀ U, ‖F U‖ ≤ 1) :
    ‖l.reading β z F - l.reading β 0 F‖ ≤ ε*l.Z β := by
  rw [reading,reading,← integral_sub (l.reading_int β z g) (l.reading_int β 0 g)]
  refine le_trans ?_ (l.variation s p v e a u)
  apply norm_integral_le_of_norm_le (l.test_int β
    ((l.multiplier_cont β z).sub continuous_const).norm)
  refine .of_forall fun U => ?_
  dsimp only
  have y : l.multiplier β 0 U = 1 := by simp [multiplier]
  rw [y,←sub_mul,←mul_sub,norm_mul,norm_mul,Complex.norm_of_nonneg (l.nn β U)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (b U)) (l.nn β U)

end TiltLaw

end ExactContacts.Curvature
