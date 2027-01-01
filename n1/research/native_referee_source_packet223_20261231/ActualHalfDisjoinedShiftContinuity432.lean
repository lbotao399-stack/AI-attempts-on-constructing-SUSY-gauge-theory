import ActualHalfDisjoinedLongPairs432
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Exact compact-word motion starts with the actual unweighted
test seminorm, BEFORE point kernels. A translation difference
costs exactly one more test derivative by the mean value theorem.
No continuity of a formal Schwinger distribution assumed. -/
namespace TargetReconstruction.Periodic.Chain.Broad
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

theorem size_shift_sub (r : ℕ) (a : Space) (f : Test) :
    size r (shift a f-f) ≤ ‖a‖*size (r+1) f := by
  refine Seminorm.finset_sup_apply_le (mul_nonneg (norm_nonneg _) (size_nonneg _ _)) fun n hn=>?_
  have hn' : n+1∈Finset.range (r+2) := by
    have h := Finset.mem_range.mp hn
    exact Finset.mem_range.mpr (by omega)
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n (⇑f)) :=
    ContDiff.differentiable_iteratedFDeriv (m:=n) (n:=((n+1:ℕ):ℕ∞))
      (by exact_mod_cast Nat.lt_succ_self n) (f.smooth _)
  have hbound (x : Space) :
      ‖fderiv ℝ (iteratedFDeriv ℝ n (⇑f)) x‖≤size (r+1) f := by
    rw [norm_fderiv_iteratedFDeriv]
    have hb : ‖iteratedFDeriv ℝ (n+1) (⇑f) x‖≤SchwartzMap.seminorm ℂ 0 (n+1) f := by
      simpa using SchwartzMap.le_seminorm ℂ 0 (n+1) f x
    exact hb.trans (Seminorm.le_finset_sup_apply hn')
  refine SchwartzMap.seminorm_le_bound ℂ 0 n _ (mul_nonneg (norm_nonneg _) (size_nonneg _ _)) fun x=>?_
  have h := (convex_univ : Convex ℝ (Set.univ:Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>(hd z)) (fun z _=>hbound z) (Set.mem_univ x) (Set.mem_univ (x-a))
  change ‖x‖^0*‖iteratedFDeriv ℝ n (⇑(shift a f-f)) x‖≤_
  rw [pow_zero,one_mul]
  change ‖iteratedFDeriv ℝ n ((⇑(shift a f))-(⇑f)) x‖≤_
  rw [iteratedFDeriv_sub_apply ((shift a f).smooth _).contDiffAt (f.smooth _).contDiffAt]
  change ‖iteratedFDeriv ℝ n (fun z=>f (z-a)) x-iteratedFDeriv ℝ n (⇑f) x‖≤_
  rw [iteratedFDeriv_comp_sub]
  have he : (x-a)-x=-a := by abel
  rw [he,norm_neg,mul_comm] at h
  exact h

end
end TargetReconstruction.Periodic.Chain.Broad
#print axioms TargetReconstruction.Periodic.Chain.Broad.size_shift_sub
