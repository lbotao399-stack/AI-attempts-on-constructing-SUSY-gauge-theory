import ExactContacts.LawSequence

/-!
# The square-root scale at the actual running inverse coupling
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

def radius (n : ℕ) (β u : ℝ) := u * Real.sqrt β / (n:ℝ)^2

theorem radius_nonneg (n : ℕ) (β : ℝ) (p : 0 ≤ x) : 0 ≤ radius n β x := by
  unfold radius;positivity

theorem radius_small (n : ℕ) [NeZero n] (p : 2 ≤ β) (v : x ≤ 1/2) :
    radius n β x ≤ β/2 := by
  have b : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have y : 1 ≤ β := by linarith
  have a := (Real.sqrt_le_iff.mpr ⟨by linarith only [y],le_self_pow₀ y (by decide : (2:ℕ) ≠ 0)⟩)
  rw [radius,div_le_iff₀ (by positivity)]
  exact (mul_le_mul v a (Real.sqrt_nonneg _) (by norm_num)).trans
    ((le_of_eq (by ring)).trans (le_mul_of_one_le_right (by positivity) b))

theorem radius_power (p : 0 ≤ β) (n : ℕ) [NeZero n] (x : ℝ) :
    (radius n β x)^2 * (n:ℝ)^4 = x^2 * β := by
  have j := NeZero.pos n
  rw [radius,div_pow,mul_pow,Real.sq_sqrt p,←pow_mul,div_mul_cancel₀ _ (by positivity)]

theorem price (p : 2 ≤ β) (v : x ≤ 1/2)
    (u : (β-radius n β x) * l.average (β-radius n β x) ≤ C*(n:ℝ)^4) :
    (radius n β x)^2 * l.average (β-radius n β x) ≤ 2*C*x^2 := by
  have y := radius_small n p v
  have m := l.average_nonneg (β-radius n β x)
  have o : β * l.average (β-radius n β x) ≤ 2*C*(n:ℝ)^4 :=
    by linarith only [u,mul_le_mul_of_nonneg_right y m]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < β)
  have k := mul_le_mul_of_nonneg_left o (sq_nonneg (radius n β x))
  have e := radius_power (show 0 ≤ β by linarith) n x
  linarith only [k,congrArg (fun z => 2*C*z) e]

end TiltLaw

end ExactContacts.Curvature
