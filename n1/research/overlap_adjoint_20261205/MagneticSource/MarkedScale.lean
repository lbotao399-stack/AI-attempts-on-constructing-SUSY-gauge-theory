import MarkedLimit

/-!
# Two distinct budgets for the support radius and the summed absolute coefficient
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {K : ℕ} {U : Config S.n} {B D : ℝ} {s : Selection}
variable {d : Band U B} {m : ℕ} {Z : Reading d m}
variable {L : List Stencil} {z : Increments S.n} {b e : ℝ}
variable {x W R J r C a : ℝ} {p : PatchChoice}

def shortList (L : List Stencil) (x R : ℝ) : Prop :=
  ∀ i ∈ L, (i.first.path.length:ℝ) ≤ R*(1+blockRadius x) ∧
    (i.second.path.length:ℝ) ≤ R*(1+blockRadius x)

theorem short_list_cost (a : shortList L x R) (b : stencilMass L ≤ J) (v : 0 ≤ R) :
    stencilPrice L ≤ 4*(1+R)*(1+blockRadius x)*J := by
  have h := stencilMass_nonneg L
  refine (short_price L a).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left b (show 0 ≤ 4*(1+R)*(1+blockRadius x) by positivity)))
  exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) (blockRadius x)]) h

theorem short_enough (R J D B : ℝ) (p : 0 ≤ D) (a : 0 ≤ B) (v : 0 ≤ R) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, targetSide x ≤ n →
      ∀ L, shortList L x R → stencilMass L ≤ J →
        stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ ≤ 1/2304 := by
  filter_upwards [side_late (2304*(4*(1+R)*J)*shiftPrice D B) 1] with x h
  intro n hn L s t
  rw [pow_one] at h
  have z := (target_positive x).trans_le hn
  rw [←div_eq_mul_inv,div_le_iff₀ z]
  refine (mul_le_mul_of_nonneg_right (short_list_cost s t v) (shiftPrice_nonneg p a)).trans ?_
  linarith only [h,hn]

def remainderCap (D B J : ℝ) (s : Selection) :=
  zeroCost D B projectionPrice ^ 4 *
    (14 * (1 + 144*(letterCost projectionPrice (complementCost D s)+4)^2*J)^2)

theorem cap_nonneg (D B J : ℝ) (s : Selection) : 0 ≤ remainderCap D B J s := by
  unfold remainderCap
  positivity

theorem remainder_cap (d : Band U B) (D : ℝ) (s : Selection)
    (u : d.A = projectionPrice) (a : stencilMass L ≤ J) :
    remainderBudget d D s L ≤ remainderCap D B J s := by
  unfold remainderBudget leadingBudget wordRadius wholeLetter remainderCap
  rw [u]
  have b := stencilMass_nonneg L
  have c := b.trans a
  gcongr

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.short_list_cost
#print axioms XuGap.MagneticGrid.short_enough
#print axioms XuGap.MagneticGrid.cap_nonneg
#print axioms XuGap.MagneticGrid.remainder_cap
