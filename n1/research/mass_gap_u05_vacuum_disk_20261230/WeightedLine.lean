import SeaDisk.Jets
import SeaDisk.OrderedRecursion

/-! Mark a spectator source by a divided-power sum over the remaining bilinear insertions. Saturation removes the endpoint in the identity for the lowering operator. -/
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
variable {n : ℕ} [NeZero n] {i j : Slot n} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}

def marked (U : Config n) (T : Obs n) :=
  ∑ j ∈ range (pairCount n+1), C (berezin U 0 (T * bilinear n ^ j)) *
    physicalMonomial (pairCount n) j

theorem saturated (U : Config n) (T : Obs n) :
    berezin U 0 (T*bilinear n^(pairCount n+1)) = 0 := by
  induction (mem_mon T) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact beyond _ _ _ (by have := double_count n; omega)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul,map_add,hx,hy,add_zero]
  | smul c x _ hx => rw [smul_mul_assoc,map_smul,hx,smul_zero]

theorem marked_lower (U : Config n) (T : Obs n) :
    lowerAt (pairCount n) (marked U T) = marked U (T * bilinear n) := by
  rw [marked,lower_sum,sum_range_succ',lower_C,lower_constant,mul_zero,
    add_zero,marked,sum_range_succ]
  have e : berezin U 0 (T * bilinear n * bilinear n ^ pairCount n) = 0 := by
    rw [mul_assoc,← pow_succ',saturated]
  rw [e,map_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro j h
  rw [lower_C,lower_next (mem_range.mp h),mul_assoc,← pow_succ']

theorem marked_zero (U : Config n) (T : Obs n) :
    jetAt (marked U T) 0 = berezin U 0 T := by
  rw [jetAt,marked,sum_range_succ']
  simp [coeff_zero_eq_eval_zero,eval_finset_sum,physicalMonomial]

#print axioms SeaDisk.marked
#print axioms SeaDisk.saturated
#print axioms SeaDisk.marked_lower
#print axioms SeaDisk.marked_zero

end SeaDisk
end
