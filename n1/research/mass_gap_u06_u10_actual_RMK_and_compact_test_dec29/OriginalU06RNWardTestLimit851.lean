import XuGap.OriginalU06RNWardTest851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped SchwartzMap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M N:OriginalU06HeatFamily851 S)
 (Q:ActualRNDiagonalRegister S.resolution)

omit [CompleteSpace H] in
theorem originalU06RNTestBudget_tendsto851 {f:SpaceTest} {g:ℕ→SpaceTest}
    (h:Tendsto g atTop (𝓝 f)) (r j:ℕ):
    Tendsto (fun i=>originalU06RNTestBudget851 M (f-g i) r j) atTop (𝓝 0):=by
  have hg:Tendsto (fun i=>f-g i) atTop (𝓝 (0:SpaceTest)):=by simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>f) atTop (𝓝 f)).sub h
  have hc:Tendsto (fun i=>originalU06ExplicitTestConstant851 M (f-g i) (r+M.degree)) atTop (𝓝 0):=by
    simpa only [originalU06ExplicitTestConstant_zero851] using
      (originalU06ExplicitTestConstant_cont851 M (r+M.degree)).continuousAt.tendsto.comp hg
  simpa only [originalU06RNTestBudget851,zero_mul] using
      (hc.mul_const (2^M.degree:ℝ)).mul_const ((1+(j:ℝ))^(r+M.degree))

omit [CompleteSpace H] in
theorem originalU06RNWardTestCost_tendsto851 {f:SpaceTest} {g:ℕ→SpaceTest}
    (h:Tendsto g atTop (𝓝 f)) (j:ℕ):
    Tendsto (fun i=>2*(Q.K*originalU06RNTestBudget851 M (f-g i) (Q.m+2) j)+
     2*originalU06RNTestBudget851 M (f-g i) 2 j*‖Q.col j‖+
     2*originalU06RNTestBudget851 N (f-g i) 2 j) atTop (𝓝 0):=by
  have h1:=((originalU06RNTestBudget_tendsto851 M h (Q.m+2) j).const_mul Q.K).const_mul 2
  have h2:=((originalU06RNTestBudget_tendsto851 M h 2 j).const_mul 2).mul_const ‖Q.col j‖
  have h3:=(originalU06RNTestBudget_tendsto851 N h 2 j).const_mul 2
  simpa only [mul_zero,zero_mul,add_zero] using (h1.add h2).add h3

/-- Countable compact test approximation suffices at every cutoff with
the selected actual same-column register. No exchange of unbounded
charge and weak limits: the difference budget is uniform in n. -/
theorem originalU06RNWardTestLimit851 {f:SpaceTest} {g:ℕ→SpaceTest}
    (h:Tendsto g atTop (𝓝 f)) (b:Bool) (j:ℕ)
    (hg:∀ i,Tendsto (originalU06RNTestWard851 M N Q (g i) b j) atTop (𝓝 0)):
    Tendsto (originalU06RNTestWard851 M N Q f b j) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds]
  intro e he
  have hc:=originalU06RNWardTestCost_tendsto851 M N Q h j
  have hoc:=Metric.tendsto_nhds.mp hc (e/2) (by positivity)
  obtain ⟨i,hi⟩:=hoc.exists
  have hi':2*(Q.K*originalU06RNTestBudget851 M (f-g i) (Q.m+2) j)+
     2*originalU06RNTestBudget851 M (f-g i) 2 j*‖Q.col j‖+
     2*originalU06RNTestBudget851 N (f-g i) 2 j<e/2:=by
    rw [Real.dist_eq,sub_zero] at hi
    exact (le_abs_self _).trans_lt hi
  filter_upwards [Metric.tendsto_nhds.mp (hg i) (e/2) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  calc
     _≤‖originalU06RNTestWard851 M N Q f b j n-originalU06RNTestWard851 M N Q (g i) b j n‖+
        ‖originalU06RNTestWard851 M N Q (g i) b j n‖:=by
          simpa only [sub_add_cancel] using (norm_add_le (originalU06RNTestWard851 M N Q f b j n-originalU06RNTestWard851 M N Q (g i) b j n) (originalU06RNTestWard851 M N Q (g i) b j n))
     _<e/2+e/2:=add_lt_add ((originalU06RNWardTestDiff851 M N Q f (g i) b j n).trans_lt hi') hn
     _=e:=by ring

#print axioms originalU06RNTestBudget_tendsto851
#print axioms originalU06RNWardTestCost_tendsto851
#print axioms originalU06RNWardTestLimit851
end
end XuGap.NativeSchwartz
