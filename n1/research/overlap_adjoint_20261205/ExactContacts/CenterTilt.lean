import ExactContacts.TiltLaw

/-!
# The tangent inequality and the action at two different temperatures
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

def deviation (β : ℝ) (U : Config n) := deficit P U - l.average β

theorem deviation_cont (β : ℝ) : Continuous (l.deviation β) :=
  (deficit_continuous P).sub continuous_const

theorem test_int (β : ℝ) {f : Config n → ℝ} (e : Continuous f) :
    Integrable (fun U => f U * l.W β U) (linkMeasure n) :=
  (e.mul (l.cont β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem deviation_zero (p : 0 ≤ β) :
    (∫ U, l.deviation β U * l.W β U ∂linkMeasure n) = 0 := by
  simp only [deviation,sub_mul]
  rw [integral_sub (l.test_int β (deficit_continuous P)) ((l.integrable β).const_mul _),
    integral_const_mul,←l.average_int β p]
  exact sub_self (l.average β * l.Z β)

theorem tilt_identity (β t : ℝ) :
    (∫ U, Real.exp (-t*l.deviation β U) * l.W β U ∂linkMeasure n) =
      Real.exp (t*(l.average β - 6*(n:ℝ)^4)) * l.Z (β+t) := by
  unfold Z
  rw [←integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun U => ?_
  dsimp only
  rw [deviation,show -t * (deficit P U - l.average β) =
    t*l.average β + -t*deficit P U by ring,Real.exp_add,mul_assoc,l.coupled,
    ←mul_assoc,←Real.exp_add]
  ring_nf

theorem tangent (p : 0 ≤ β) (t : ℝ) :
    l.Z β ≤ Real.exp (t*(l.average β - 6*(n:ℝ)^4)) * l.Z (β+t) := by
  have e := l.test_int β (l.deviation_cont β)
  have g : Continuous (fun U => Real.exp (-t*l.deviation β U)) :=
    (continuous_const.mul (l.deviation_cont β)).rexp
  have s := integral_mono ((e.const_mul (-t)).add (l.integrable β)) (l.test_int β g)
    (fun U => show -t*(l.deviation β U * l.W β U) + l.W β U ≤ _ from by
      rw [←mul_assoc,← add_one_mul]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (l.nn β U))
  simp only [Pi.add_apply] at s
  rwa [integral_add (e.const_mul _) (l.integrable β),integral_const_mul,l.deviation_zero p,
    mul_zero,zero_add,l.tilt_identity] at s

end TiltLaw

end ExactContacts.Curvature
