import XuGap.OriginalU06RNCompactRead851
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory Topology Filter
open scoped SchwartzMap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {S:JointSpectrum H} {T:JointSpectrum K}
  (M:OriginalU06HeatFamily851 S) (N:OriginalU06HeatFamily851 T)
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hAdd:∀ (x y:closure (range B)),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
  (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:H→L[ℂ]H)∈closure (range B))
  (hA:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hAdd x y⟩=R x+R y)
  (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:H→L[ℂ]H),hSmul c x⟩=c•R x)
  (hD:∀ x y,dist (R x) (R y)≤dist x y)

theorem originalU06RNActualBlock_normSummable851 (f:SpaceTest) (k:ℕ):
    Summable (fun j=>‖originalU06ActualBlock851 M f j k‖):=by
  let C:=originalU06RNTestBudget851 M f 2 k
  have hs:Summable (fun j:ℕ=>C*(1/(1+(j:ℝ))^2)):=square_weight_sum.mul_left C
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hs
  intro j
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  have h:=originalU06ActualRow_explicit851 M f 2 j k
  simpa only [C,originalU06RNTestBudget851,mul_comm ‖originalU06ActualBlock851 M f j k‖] using h

include hAdd hSmul hA hS hD in
/-- The actual compact full-output column, not just one finite corner,
is the norm read of its exact same original column. -/
theorem originalU06RNActualColumnRead851 (f:SpaceTest)
    (hRow:∀ j k,OriginalRNReadEq851 B R (originalU06ActualBlock851 M f j k)
      (originalU06ActualBlock851 N f j k)) (k:ℕ):
    OriginalRNReadEq851 B R ((originalU06RNFullRegister851 M f).cols k)
      ((originalU06RNFullRegister851 N f).cols k):=by
  rw [originalU06RNFullRegister_cols851,originalU06RNFullRegister_cols851]
  exact originalRNReadEq_tsum851 B R hAdd hSmul hA hS hD
    (fun j=>originalU06ActualBlock851 M f j k) (fun j=>originalU06ActualBlock851 N f j k)
    (originalU06RNActualBlock_normSummable851 M f k) (fun j=>hRow j k)

#print axioms originalU06RNActualBlock_normSummable851
#print axioms originalU06RNActualColumnRead851
end
end XuGap.NativeSchwartz
