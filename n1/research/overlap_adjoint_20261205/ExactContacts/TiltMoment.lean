import ExactContacts.TiltPhase

/-!
# An integrated comparison that uses the change of the mean on one interval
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

theorem change_nn (s : 0 ≤ β-h) (p : 0 ≤ h) : 0 ≤ l.change β h := by
  have q := s.trans (sub_le_self _ p)
  exact mul_nonneg p (sub_nonneg.mpr (l.antitone s (show 0 ≤ β+h by positivity) (by linarith)))

theorem change_integral (s : 0 ≤ β-h) (p : 0 ≤ h) (a : l.change β h ≤ 1/2)
    {f : Config n → ℝ} (c : Continuous f)
    (u : ∀ U, f U ≤ 8*(Real.exp (h*l.deviation β U) + Real.exp (-h*l.deviation β U) - 2)) :
    (∫ U, f U * l.W β U ∂linkMeasure n) ≤ 32*l.change β h * l.Z β := by
  let g := fun y (U : Config n) => Real.exp (y*l.deviation β U) * l.W β U
  have y (v) : Integrable (g v) (linkMeasure n) :=
    l.test_int β (continuous_const.mul (l.deviation_cont β)).rexp
  have d := (l.integrable β).const_mul 2
  have e := integral_mono (l.test_int β c) ((((y h).add (y (-h))).sub d).const_mul 8)
    (fun U => (mul_le_mul_of_nonneg_right (u U) (l.nn β U)).trans_eq
      (by simp only [mul_assoc,sub_mul,add_mul,g,Pi.sub_apply,Pi.add_apply]))
  simp only [Pi.sub_apply,Pi.add_apply] at e
  rw [integral_const_mul,integral_sub (f:=fun U => g h U + g (-h) U) ((y h).add (y (-h))) d,
      integral_add (y h) (y (-h)),integral_const_mul] at e
  obtain ⟨j,k⟩ := l.both_tails s p
  have v := mul_le_mul_of_nonneg_right (small_real (l.change_nn s p) a)
    (show 0 ≤ l.Z β from integral_nonneg (l.nn β))
  change (∫ U, g h U ∂linkMeasure n) ≤ _ at j
  change (∫ U, g (-h) U ∂linkMeasure n) ≤ _ at k
  unfold Z at *
  linarith only [e,j,k,v]

end TiltLaw

end ExactContacts.Curvature
