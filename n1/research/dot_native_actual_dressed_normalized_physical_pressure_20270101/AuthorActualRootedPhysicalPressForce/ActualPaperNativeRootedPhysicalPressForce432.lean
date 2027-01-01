import ActualPaperWilsonNativePressureScalar432
import ActualPaperNativeRootedScalarRate432
import ActualPaperNativeRootedForceProperties432
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped BigOperators Classical ContDiff Topology Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 800000
variable {n:Side}
/-- The original physical Hub and Force addresses are literally the native
complete rooted types used above, on the actual doubled period. -/
theorem actualPaperNativeHubEq432(n:Side):Hub n=ActualNativeStartupHub432 (More n):=rfl
theorem actualPaperNativeForceEq432(n:Side):Force n=ActualNativeStartupForce432 (More n):=rfl
theorem actualPaperNativeStrictGoodEq432(t:ℝ)(D:Support (More n))(U:Pane n):
    pingS t D U↔actualPaperNativeStrictGood432 t D U:=Iff.rfl
theorem actualPaperNativeOpenGEq432(p:BudgetPoint)(I:Support (More n))(a:tangD n):
    openG p I a=actualPaperNativeOpenG432 p I a:=rfl
/-- The actual physical PressB scalar entry. All true mixed jets before
period use exact native rooted donor, not a fitted derivative callback. -/
theorem actualPaperNativeRootedPhysicalPress432(k pwr:ℕ):
    ∃C δ:ℝ,0<C∧0<δ∧δ≤1∧∀b:BudgetPoint,b.order=k→b.power=pwr→b.threshold≤δ→
      ∀(n:Side)(c:Clip)(β h:ℝ)(X:Hub n),
        PressB b X
          (fun U=>actualPaperNativeMold432 n (actualPaperNativeRootedScalar432 c β X U)) h
          (actualPaperNativeRootedPrice432 b c β C X):=by
  obtain ⟨C,δ,hC,hδ,hδ1,hM⟩:=actualPaperNativeRootedMixed432 k pwr
  refine ⟨C,δ,hC,hδ,hδ1,fun b hb hp hd n c β h X=>?_⟩
  apply actualPaperNativeScalarPressB432 b X _ h _
    (actualPaperNativeRootedRegular432 b c β X)
  intro U hU
  let f:=actualPaperNativeRootedScalar432 c β X ∘ increment U
  have H:ContDiffAt ℝ (b.order:ℕ∞) f 0:=(actualPaperNativeRootedRegular432 b c β X).smooth U (ping_le hU)
  change Signs b X.val.1 (Complex.ofRealCLM ∘ f) _
  refine ⟨?_,Complex.ofRealCLM.contDiff.contDiffAt.comp _ H,fun j hj w hw=>?_⟩
  · unfold actualPaperNativeRootedPrice432
    apply Finset.sum_nonneg;intro p _
    split_ifs
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) hC.le) (pow_nonneg b.threshold_pos.le _)
    · exact le_rfl
  · have H':ContDiffAt ℝ j f 0:=H.of_le (Nat.cast_le.mpr hj)
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left H' le_rfl]
    change ‖Complex.ofRealCLM (iteratedFDeriv ℝ j f 0 w)‖≤_
    rw [Complex.ofRealCLM_apply,Complex.norm_real]
    exact hM b hb hp hd (More n) c β X U (ping_le hU) j (by simpa [hb] using hj) w hw
/-- Actual physical ForceB entries for real and imaginary parts (both
real scalar maps), directly supplied by exact rooted local properties,
openG derivative zero and the original Loan numerical cap. -/
theorem actualPaperNativeRootedPhysicalForce432(b:BudgetPoint)(c:Clip)(z:ℂ)(r l σ κ γ h:ℝ)
    (hc:Decent c b)(hL:Start.Loan b l σ κ γ)(hz:l≤z.re)(X:Force n)(part:Bool):
    let f:Pane n→ℝ:=fun U=>if part then (actualPaperNativeRootedForceComplex432 c b z r X U).im
      else (actualPaperNativeRootedForceComplex432 c b z r X U).re
    ForceB b X (fun U=>actualPaperNativeMold432 n (f U.1)) h
      (actualPaperNativeForcePay432 b σ X):=by
  intro f
  let g:=actualPaperNativeRootedForceComplex432 c b z r X
  have hnonneg:0≤actualPaperNativeForcePay432 b σ X:=by
    unfold actualPaperNativeForcePay432 Start.offer
    split_ifs <;> positivity
  apply actualPaperNativeScalarForceB432 b X f h _ hnonneg
  · intro U V hUV
    dsimp [f]
    rw [actualPaperNativeRootedForceLocal432 c b z r X hc U V hUV]
  · by_cases hp:part <;> simp only [f,hp,if_true,if_false]
    · exact Complex.continuous_im.measurable.comp (actualPaperNativeRootedForceMeas432 c b z r X)
    · exact Complex.continuous_re.measurable.comp (actualPaperNativeRootedForceMeas432 c b z r X)
  · intro k U
    dsimp [f]
    rw [actualPaperNativeRootedForceGauge432 c b z r X k U]
  · intro U hF
    apply actualPaperNativeRootedForceProtect432 c b z r X U
    intro hg
    apply hF
    dsimp [f]
    rw [hg];simp
  · intro hn U
    dsimp [f]
    rw [actualPaperNativeRootedForceReadZero432 c b z r X hc hn U];simp
  · intro U a
    dsimp [f]
    rw [actualPaperNativeOpenGEq432,actualPaperNativeRootedForceOpenG432 c b z r X hc U a]
  · intro U hU
    have hcap:=actualPaperNativeRootedComplexCap432 c b z r l σ κ γ hc hL hz X U
      ((actualPaperNativeStrictGoodEq432 _ _ _).mp hU)
    by_cases hp:part
    · simp only [f,hp,if_true,Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans hcap
    · simp only [f,hp,if_false,Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans hcap
end
end Paper
#print axioms Paper.actualPaperNativeHubEq432
#print axioms Paper.actualPaperNativeForceEq432
#print axioms Paper.actualPaperNativeStrictGoodEq432
#print axioms Paper.actualPaperNativeOpenGEq432
#print axioms Paper.actualPaperNativeRootedPhysicalPress432
#print axioms Paper.actualPaperNativeRootedPhysicalForce432
