import ExactContacts.ThermalVariation

/-!
# A nonvanishing denominator and a bound for all normalized complex ratios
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

theorem reading_real (β : ℝ) (F : Config n → ℂ) :
    l.reading β 0 F = ∫ U, F U * (l.W β U : ℂ) ∂linkMeasure n := by simp [reading,multiplier]

theorem reading_one (β : ℝ) :
    l.reading β 0 1 = (l.Z β : ℂ) := by
  simp [l.reading_real,Z,integral_complex_ofReal]

theorem majority (s : 0 ≤ β-h) (p : 0 ≤ h) (v : 0 < ε) (e : ε ≤ 1/2)
    (a : 32*l.change β h ≤ ε^2) {z : ℂ} (u : ‖z‖ ≤ h/2) :
    ‖l.reading β z 1 - (l.Z β : ℂ)‖ ≤ ε*l.Z β ∧
    l.Z β/2 ≤ ‖l.reading β z 1‖ ∧ l.reading β z 1 ≠ 0 := by
  have q : 0 < l.Z β := l.positive _ (by linarith)
  have j := l.test_change s p v (by linarith) a u (F:=1) continuous_const (by simp)
  rw [l.reading_one] at j
  have f := norm_sub_norm_le (l.Z β : ℂ) (l.reading β z 1)
  rw [norm_sub_rev,Complex.norm_of_nonneg q.le] at f
  have w : l.Z β/2 ≤ ‖l.reading β z 1‖ := by
    linarith only [f,j,mul_le_mul_of_nonneg_right e q.le]
  exact ⟨j,w,norm_pos_iff.mp ((half_pos q).trans_le w)⟩

theorem ratio_error (s : 0 ≤ β-h) (p : 0 ≤ h) (v : 0 < ε) (e : ε ≤ 1/2)
    (a : 32*l.change β h ≤ ε^2) {z : ℂ} (u : ‖z‖ ≤ h/2)
    {F : Config n → ℂ} (g : Continuous F) (b : ∀ U, ‖F U‖ ≤ 1) :
    ‖l.reading β z F / l.reading β z 1 - l.reading β 0 F / (l.Z β : ℂ)‖ ≤ 4*ε := by
  have q : 0 < l.Z β := l.positive _ (by linarith)
  have d := Complex.ofReal_ne_zero.mpr q.ne'
  obtain ⟨w,y,j⟩ := l.majority s p v e a u
  have t := l.test_change s p v (by linarith) a u g b
  have m : ‖l.reading β 0 F‖ ≤ l.Z β := by
    rw [l.reading_real]
    apply norm_integral_le_of_norm_le (l.integrable β)
    refine .of_forall fun U => ?_
    dsimp only
    rw [norm_mul,Complex.norm_of_nonneg (l.nn β U)]
    exact mul_le_of_le_one_left (l.nn β U) (b U)
  let B := l.reading β 0 F / (l.Z β : ℂ)
  have r : ‖B‖ ≤ 1 := by
    rw [show B = _ from rfl,norm_div,Complex.norm_of_nonneg q.le,div_le_one q]
    exact m
  change ‖_ - B‖ ≤ _
  have z₀ : l.reading β z F / l.reading β z 1 - B =
      (l.reading β z F - l.reading β 0 F - B*(l.reading β z 1 - (l.Z β:ℂ))) / l.reading β z 1 := by
    unfold B
    field_simp
    ring
  rw [z₀,norm_div,div_le_iff₀ (norm_pos_iff.mpr j)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h₀ := (mul_le_of_le_one_left (norm_nonneg _) r).trans w
  linarith only [t,h₀,mul_le_mul_of_nonneg_left y v.le]

end TiltLaw

end ExactContacts.Curvature
