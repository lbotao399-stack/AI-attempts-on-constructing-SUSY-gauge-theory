import XuGap.NativeChartPartition947
import XuGap.NativeGridMultiShift947
namespace XuGap.NativeChartProduct947
noncomputable section
open Real Set
open scoped BigOperators
open XuGap.NativeGridShift947 XuGap.NativeChartPartition947 XuGap.NativeGridCells947 XuGap.NativeGridTranslation947

abbrev Chart := Fin 4→Bool

def chartCutoff (c:Chart) (x:Position):ℝ := ∏ i:Fin 4,chartAxisCutoff (c i) (x i)

theorem chartCutoff_contDiff (c:Chart) (k:ℕ∞) : ContDiff ℝ k (chartCutoff c) := by
  have h (i:Fin 4): ContDiff ℝ k (fun x:Position=>chartAxisCutoff (c i) (x i)):=
    (chartAxisCutoff_contDiff (c i) k).comp ((ContinuousLinearMap.proj i : Position→L[ℝ]ℝ).contDiff)
  unfold chartCutoff
  have hprod (s:Finset (Fin 4)):ContDiff ℝ k (fun x:Position=>∏ i∈s,chartAxisCutoff (c i) (x i)):=by
    induction s using Finset.induction_on with
    | empty => simp; exact contDiff_const
    | @insert i s hi hs => simpa only [Finset.prod_insert hi] using (h i).mul hs
  exact hprod Finset.univ

theorem chartCutoff_square_partition (x:Position) : ∑ c:Chart,(chartCutoff c x)^2=1 := by
  unfold chartCutoff
  simp_rw [←Finset.prod_pow]
  calc
    _ = ∏ i:Fin 4,∑ b:Bool,chartAxisCutoff b (x i)^2 := (Fintype.prod_sum (fun (i:Fin 4) (b:Bool)=>chartAxisCutoff b (x i)^2)).symm
    _ = 1 := by simp_rw [chartAxisCutoff_sq_sum]; simp

theorem chartCutoff_unit_period (c:Chart) (i:Fin 4) (x:Position) :
    chartCutoff c (shiftCoord i 1 x)=chartCutoff c x := by
  unfold chartCutoff
  apply Finset.prod_congr rfl
  intro j hj
  by_cases h:j=i
  · subst j
    simpa [shiftCoord] using chartAxisCutoff_periodic (c i) (x i)
  · simp [shiftCoord,h]

theorem chartCutoff_support (c:Chart) (x:Position)
    (hcenter:∀ i,|x i-chartCenter (c i)|≤1/2) (h:chartCutoff c x≠0) :
    ∀ i,|x i-chartCenter (c i)|<1/3 := by
  intro i
  apply chartAxisCutoff_support _ _ (hcenter i)
  intro hi
  apply h
  unfold chartCutoff
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- The sixteen actual coordinate chart cutoffs have a true
partition-square on all cover lifts; no gauge seam is modified. -/
theorem chartCutoff_sq_norm_le_one (c:Chart) (x:Position) : |chartCutoff c x|≤1 := by
  have h:=Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset Chart))=>sq_nonneg (chartCutoff j x))
    (Finset.mem_univ c)
  rw [chartCutoff_square_partition] at h
  nlinarith [sq_abs (chartCutoff c x),abs_nonneg (chartCutoff c x)]

end
end XuGap.NativeChartProduct947
#print axioms XuGap.NativeChartProduct947.chartCutoff_contDiff
#print axioms XuGap.NativeChartProduct947.chartCutoff_square_partition
#print axioms XuGap.NativeChartProduct947.chartCutoff_unit_period
#print axioms XuGap.NativeChartProduct947.chartCutoff_support
#print axioms XuGap.NativeChartProduct947.chartCutoff_sq_norm_le_one
