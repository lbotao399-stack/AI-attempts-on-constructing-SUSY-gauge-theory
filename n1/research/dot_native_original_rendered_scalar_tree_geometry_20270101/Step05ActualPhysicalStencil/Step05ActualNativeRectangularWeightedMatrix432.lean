import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-! Weighted absolute row/column price for actual matrices whose
rows and columns are different native physical slot rosters. This
is an exact algebraic helper, not yet a physical source estimate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
variable {X I J K:Type}[PseudoMetricSpace X]
  [Fintype I][Fintype J][Fintype K]

def rawTopNativeRectWeight432 (a:I→X)(b:J→X)(ρ:ℝ)(A:Matrix I J ℝ)(i:I)(j:J):ℝ:=
  Real.exp (ρ*dist (a i) (b j))*|A i j|

theorem rawTopNativeRectWeightProduct432 (a:I→X)(b:J→X)(c:K→X)
    (ρ:ℝ)(hρ:0≤ρ)(A:Matrix I J ℝ)(B:Matrix J K ℝ)(i:I)(k:K):
    rawTopNativeRectWeight432 a c ρ (A*B) i k≤
      ∑j:J,rawTopNativeRectWeight432 a b ρ A i j*rawTopNativeRectWeight432 b c ρ B j k:=by
  unfold rawTopNativeRectWeight432
  rw [Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  have hd:=mul_le_mul_of_nonneg_left (dist_triangle (a i) (b j) (c k)) hρ
  have he:Real.exp (ρ*dist (a i) (c k))≤Real.exp (ρ*dist (a i) (b j))*Real.exp (ρ*dist (b j) (c k)):=by
    rw [←Real.exp_add,←mul_add]
    exact Real.exp_le_exp.mpr hd
  calc
    _≤(Real.exp (ρ*dist (a i) (b j))*Real.exp (ρ*dist (b j) (c k)))*(|A i j| *|B j k|):=mul_le_mul_of_nonneg_right he (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _=_:=by ring

theorem rawTopNativeRectWeightRowsProduct432 (a:I→X)(b:J→X)(c:K→X)
    (ρ:ℝ)(hρ:0≤ρ)(A:Matrix I J ℝ)(B:Matrix J K ℝ)
    (C D:ℝ)(hC:0≤C)(hD:0≤D)
    (hA:∀i,∑j:J,rawTopNativeRectWeight432 a b ρ A i j≤C)
    (hB:∀j,∑k:K,rawTopNativeRectWeight432 b c ρ B j k≤D):
    ∀i,∑k:K,rawTopNativeRectWeight432 a c ρ (A*B) i k≤C*D:=by
  intro i
  refine (Finset.sum_le_sum (fun k _=>rawTopNativeRectWeightProduct432 a b c ρ hρ A B i k)).trans ?_
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hB j) (by unfold rawTopNativeRectWeight432;positivity))).trans ?_
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hA i) hD

theorem rawTopNativeRectWeightTranspose432(a:I→X)(b:J→X)(ρ:ℝ)(A:Matrix I J ℝ)(i:I)(j:J):
    rawTopNativeRectWeight432 b a ρ Aᵀ j i=rawTopNativeRectWeight432 a b ρ A i j:=by
  unfold rawTopNativeRectWeight432
  rw [Matrix.transpose_apply,dist_comm]

theorem rawTopNativeRectWeightColsProduct432(a:I→X)(b:J→X)(c:K→X)
    (ρ:ℝ)(hρ:0≤ρ)(A:Matrix I J ℝ)(B:Matrix J K ℝ)
    (C D:ℝ)(hC:0≤C)(hD:0≤D)
    (hA:∀j,∑i:I,rawTopNativeRectWeight432 a b ρ A i j≤C)
    (hB:∀k,∑j:J,rawTopNativeRectWeight432 b c ρ B j k≤D):
    ∀k,∑i:I,rawTopNativeRectWeight432 a c ρ (A*B) i k≤C*D:=by
  have h:=rawTopNativeRectWeightRowsProduct432 c b a ρ hρ Bᵀ Aᵀ D C hD hC
    (by simpa only [rawTopNativeRectWeightTranspose432] using hB)
    (by simpa only [rawTopNativeRectWeightTranspose432] using hA)
  simpa only [←Matrix.transpose_mul,rawTopNativeRectWeightTranspose432,mul_comm D C] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRectWeightRowsProduct432
#print axioms Step17Source.Occupied.Marked.rawTopNativeRectWeightColsProduct432
