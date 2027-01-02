import ExactContacts.ResponseIntegral

/-!
# Control of finite differences of the logarithm without differentiating the schedule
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

theorem tangent_log (s : 0 ≤ β) (v : 0 ≤ β+t) :
    t*(6*(n:ℝ)^4-l.average β) ≤ Real.log (l.Z (β+t)) - Real.log (l.Z β) ∧
    Real.log (l.Z (β+t)) - Real.log (l.Z β) ≤ t*(6*(n:ℝ)^4-l.average (β+t)) := by
  have a : 0 < l.Z β := l.positive _ s
  have b : 0 < l.Z (β+t) := l.positive _ v
  have z := Real.log_le_log a (l.tangent s t)
  rw [Real.log_mul (Real.exp_pos _).ne' b.ne',Real.log_exp] at z
  have e := l.tangent v (-t)
  rw [add_neg_cancel_right] at e
  have j := Real.log_le_log b e
  rw [Real.log_mul (Real.exp_pos _).ne' a.ne',Real.log_exp] at j
  constructor <;> linarith only [z,j]

def step (β t : ℝ) := (Real.log (l.Z (β+t))-Real.log (l.Z β)) / t

theorem slope_response (s : 0 ≤ β) (v : 0 ≤ β+t) (a : t ≠ 0) :
    |l.step β t - (6*(n:ℝ)^4-l.average β)| ≤ |l.average (β+t)-l.average β| := by
  obtain ⟨j,k⟩ := l.tangent_log s v
  have p : 0 ≤ Real.log (l.Z (β+t)) - Real.log (l.Z β) -
      t*(6*(n:ℝ)^4-l.average β) := sub_nonneg.mpr j
  rw [step,div_sub' a,abs_div,div_le_iff₀ (abs_pos.mpr a),←abs_mul]
  rw [abs_of_nonneg p]
  exact le_trans (by linarith only [k]) (neg_le_abs _)

theorem step_bound (g : l.Stable β h ε) (s : 0 ≤ β-h) (u : |t| ≤ h/2) (a : t ≠ 0) :
    h^2 * |l.step β t - (6*(n:ℝ)^4-l.average β)| ≤ 17*ε^2 * |t| := by
  have d := abs_le.mp u
  exact (mul_le_mul_of_nonneg_left (l.slope_response (by linarith) (by linarith) a)
    (sq_nonneg h)).trans (l.response_bound g s u)

end TiltLaw

end ExactContacts.Curvature
