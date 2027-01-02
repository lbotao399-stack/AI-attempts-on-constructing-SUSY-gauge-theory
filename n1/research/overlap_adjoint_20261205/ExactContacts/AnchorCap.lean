import ExactContacts.AnchorWeight

/-!
# Every nonnegative insertion admits a deterministic bound and the calibrated ones gain a factor of the coupling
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

open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01 XuGap.MagneticGrid

theorem deficit_cap (P : Bool) (U : Config n) : deficit P U ≤ 12*(n:ℝ)^4 := by
  rw [deficit_eq,show 12*(n:ℝ)^4 = 2 * (6*(n:ℝ)^4) by ring,←six_per_site]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun μ _ =>
    Finset.sum_le_sum fun ν _ => ?_
  split
  · have h : ‖1-face P U i μ ν‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      unfold face
      split <;> rw [norm_one,LatticeMove.plaquette_eq,fund_norm_one] <;> norm_num
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]
  simp

theorem average_cap (p : 0 ≤ β) : l.average β ≤ 12*(n:ℝ)^4 := by
  rw [average,div_le_iff₀ (show 0 < l.Z β from l.positive _ p),Z,←integral_const_mul]
  exact integral_mono (l.test_int _ (deficit_continuous P)) ((l.integrable _).const_mul _)
    fun U => mul_le_mul_of_nonneg_right (deficit_cap _ _) (l.nn _ _)

theorem warm_of_floor {B : ℝ} (b : 0 < B) (q : 0 < c) (p : 0 ≤ β) (k : β ≤ (n:ℝ)^2)
    (e : ∀ U, l.W β U ≤ B^(n^4)*bare P β U)
    (s : scale n β*c^(n^4) ≤ l.Z β) : l.warmCost β (B*upperCost/c) := by
  have i := exp_int P (β/2) (bare_continuous (n:=n) P β)
  unfold warmCost
  refine (integral_mono (exp_int P (β/2) (l.cont _)) (i.const_mul (B^(n^4))) ?_).trans ?_
  · intro U
    dsimp only
    rw [mul_left_comm (B^(n^4))]
    exact mul_le_mul_of_nonneg_left (e U) (Real.exp_pos _).le
  rw [integral_const_mul]
  refine pay (by exact div_pos (mul_pos b upper_pos) q) b s ?_
  rw [div_mul_cancel₀ _ q.ne',mul_div_cancel_left₀ _ b.ne']
  exact warm _ _ p k

end TiltLaw

end ExactContacts.Curvature
