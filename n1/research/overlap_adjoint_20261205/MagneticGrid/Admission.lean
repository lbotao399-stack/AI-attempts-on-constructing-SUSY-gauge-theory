import OrderedReading
import XuGap.MagneticPatch

/-!
# The actual terminal weak and repair thresholds
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open MeasureTheory
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat)
open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {K : ℕ} {U : Config S.n}

def weak (x : ℝ) : ℝ := Real.exp ((Real.log (Real.log x))^2) / Real.sqrt x

def chartPrice (s : Selection) : ℝ := (patch_bound s.ε).choose

theorem chart_positive (s : Selection) : 0 < chartPrice s := (patch_bound s.ε).choose_spec.1

/-- The two delays are numerical, separate from all measure estimates.
The side, spacing, source norm and probe frequency are held fixed. -/
structure Terminal (S : MagneticScales) (K : ℕ) where
  s : Selection
  B : ℝ
  timed : ready s B S.n K
  small : 192*S.c ≤ s.ε
  chart : S.c ≤ 1/5832
  repair : ℝ
  cutoff : chartPrice s*(S.n:ℝ)⁻¹^2 < min (weak S.x) repair

def center (a : Terminal S K) : Config S.n := reference a.s.ε S.n

def good (a : Terminal S K) (U : Config S.n) : Prop :=
  ∀ (x : Site S.n) (i j : Fin 4), i ≠ j →
    ‖(coverSquare U x i j:Mat)-1‖ < weak S.x ∧ ‖(coverSquare U x i j:Mat)-1‖ < a.repair

theorem terminal_admission (a : Terminal S K)
    (q : U ∈ patch (center a) ((S.n:ℝ)⁻¹^4)) : good a U := by
  intro x i j ne
  exact lt_min_iff.mp (((patch_bound a.s.ε).choose_spec.2 S.n U q x i j ne).trans_lt a.cutoff)

theorem frequency_positive (a : Terminal S K) : 0 < K := by
  exact_mod_cast a.s.hJ.trans_le a.timed.1

theorem square_budget (x C : ℝ) (hx : 0 < x)
    (s : ℝ)
    (h : Real.sqrt x * s ≤ (S.n:ℝ)^2 * Real.exp ((Real.log (Real.log x))^2))
    (large : C < s) : C*(S.n:ℝ)⁻¹^2 < weak x := by
  have hn : 0 < (S.n:ℝ) := Nat.cast_pos.mpr S.hn
  rw [weak,inv_pow,←div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [h,mul_lt_mul_of_pos_right large (Real.sqrt_pos.mpr hx)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.chart_positive
#print axioms XuGap.MagneticGrid.terminal_admission
#print axioms XuGap.MagneticGrid.frequency_positive
#print axioms XuGap.MagneticGrid.square_budget
