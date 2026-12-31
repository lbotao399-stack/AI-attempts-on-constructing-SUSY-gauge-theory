import SeaDisk.Dominance
import SeaDisk.AllPositive
import SeaDisk.Unmarked

/-! One upper bound on an additive moment simultaneously bounds every earlier physical coefficient. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

theorem later_moment (hn : Even n) (β : ℝ) (h : j ≤ k) (b : k ≤ pairCount n) :
    ‖(relative n β).coeff j‖ ≤ (amplitude n β k).re / (k.factorial:ℝ) := by
  have g := mul_le_mul_of_nonneg_left (lift_dominates (sea_bright hn β) h b)
    (norm_nonneg (denominator (n:=n) β 0)⁻¹)
  have e : ‖(generating n β).coeff k‖ =
      ‖(denominator (n:=n) β 0)⁻¹‖ *
        ‖(fugacityLift (pairCount n) (sea n β)).coeff k‖ := by
    rw [generating_lift,mul_comm,coeff_C_mul,norm_mul]
  rw [← e,generating_coeff β b,norm_div,Complex.norm_natCast] at g
  rw [relative,coeff_C_mul,norm_mul,amplitude_re hn]
  exact g

theorem from_later (hn : Even n) (β : ℝ) (h : j ≤ k) (b : k ≤ pairCount n)
    (v : (amplitude n β k).re ≤ (k.factorial:ℝ) * a) :
    ‖(relative n β).coeff j‖ ≤ a := by
  apply le_trans (later_moment hn β h b)
  rw [div_le_iff₀ (show 0 < (k.factorial:ℝ) by exact_mod_cast Nat.factorial_pos _),mul_comm]
  exact v

#print axioms SeaDisk.later_moment
#print axioms SeaDisk.from_later

end SeaDisk
end
