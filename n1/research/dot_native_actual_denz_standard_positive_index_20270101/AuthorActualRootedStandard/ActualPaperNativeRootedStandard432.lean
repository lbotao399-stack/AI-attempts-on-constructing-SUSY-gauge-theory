import ActualPaperNativeRootedPhysicalPressForce432
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.CF.Scroll YM.Lattice YM.RG YM.Wilson YM.WilsonStartup YM.CF.Tap
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 700000
variable {n:Side}
def actualPaperNativeRootedRegArray432(c:Clip)(β:ℝ):RegBudget n:=
  fun X U=>actualPaperNativeMold432 n (actualPaperNativeRootedScalar432 c β X U)
theorem actualPaperNativeRootedRegPane432(c:Clip)(β:ℝ)(X:Hub n)(U:Pane n):
    Pastry.pane (actualPaperNativeRootedRegArray432 c β X U)=
      (actualPaperNativeRootedScalar432 c β X U:ℂ):=by
  unfold actualPaperNativeRootedRegArray432
  rw [actualPaperNativeMoldValue432,actualPaperNativeHollowPane432]
theorem actualPaperNativeRootedRegCrumb432(c:Clip)(β:ℝ)(X:Hub n)(U:Pane n)(V:Finset (Dwell n))(h:V≠∅):
    crumb (actualPaperNativeRootedRegArray432 c β X U).val V=0:=by
  unfold actualPaperNativeRootedRegArray432
  rw [actualPaperNativeMoldValue432]
  exact actualPaperNativeHollowCrumb432 _ V h
theorem actualPaperNativeRootedThemeZero432(c:Clip)(β:ℝ)(X:Hub n):
    theme (actualPaperNativeRootedRegArray432 c β) X=0:=by
  funext p
  unfold theme
  have hMot(s:Hub n)(i j:Single n):motP (actualPaperNativeRootedRegArray432 c β) s i j=0:=by
    unfold motP
    dsimp only
    rw [actualPaperNativeRootedRegCrumb432 c β s 1 _ (by simp),mul_zero]
  have hInsp(s:Hub n):insp (actualPaperNativeRootedRegArray432 c β) s=0:=by
    ext i j
    simp [insp,hMot]
  have hb(v:Site n):rebate (actualPaperNativeRootedRegArray432 c β) X v=0:=by
    ext i j
    simp [rebate,hInsp]
  simp only [hb,smul_zero,Finset.sum_const_zero,Pi.zero_apply]
theorem actualPaperNativeRootedStandard432(c:Clip)(β:ℝ)(b:BudgetPoint)(j:ℕ)(M:YM.CF.Tulip.Male):
    Standard b (actualPaperNativeRootedRegArray432 (n:=n) c β) j M:=by
  refine ⟨fun X=>?_,fun X _ x y _ _=>?_,fun X _=>?_⟩
  · rw [actualPaperNativeRootedRegPane432,actualPaperNativeRootedZero432,Complex.ofReal_zero]
  · simp_rw [actualPaperNativeRootedRegPane432]
    let f:=fun a:tangD n=>actualPaperNativeRootedScalar432 c β X (increment 1 a)
    change (iteratedFDeriv ℝ 2 (Complex.ofRealCLM ∘ f) 0) ![x,y]=0
    have h2:2≤b.order:=(by decide : 2≤6).trans b.order_ge
    have H:ContDiffAt ℝ 2 f 0:=
      ((actualPaperNativeRootedRegular432 b c β X).smooth 1 (ping_le (ping_f b X.val.2))).of_le
        (Nat.cast_le.mpr h2)
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left H le_rfl]
    change Complex.ofRealCLM (logHessian (actualPaperNativeRootedScalar432 c β X) x y)=0
    rw [actualPaperNativeRootedHessian432,map_zero]
  · rw [actualPaperNativeRootedThemeZero432]
    have ho:potion j M (0:YM.Bloch.Momentum→Pal)=0:=by funext p;simp [potion]
    rw [ho]
    exact ⟨⟨by intro s b U v p hp; simp [Scroll.sings,Scroll.windX,Thera.jazz,cc], by intro g p hp;simp [Commute], by intro i;exact differentiableAt_const _⟩,
      ⟨rfl,fun i=>hasDerivAt_const _ _⟩⟩
end
end Paper
#print axioms Paper.actualPaperNativeRootedRegPane432
#print axioms Paper.actualPaperNativeRootedRegCrumb432
#print axioms Paper.actualPaperNativeRootedThemeZero432
#print axioms Paper.actualPaperNativeRootedStandard432
