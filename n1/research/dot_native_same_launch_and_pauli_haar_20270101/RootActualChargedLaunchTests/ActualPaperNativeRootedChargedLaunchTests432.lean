import ActualPaperNativeRootedStartupTests432
import ActualPaperNativeRootedChargedPrefix432

/-! Same literal real GramM launch for quantitative physical IncX/Dark,
original Standard, source-prefix Ionic/Mint and Canonical. The original
explicit budget, cutoff and Force cost premises remain. No full original
Stage.API import or fitted trajectory claim. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.CF.Scroll YM.CF.Tap YM.CF.Rush YM.CF.SU YM.CF.Paige YM.CF.Spire YM.Lattice YM.RG YM.Wilson YM.WilsonStartup YM.Bloch YM.Laurent Matrix Finset Filter
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPaperNativeRootedChargedLaunchTests432(k pwr:ℕ):
    ∃ C δ:ℝ,0<C∧0<δ∧δ≤1∧
      ∀ b:BudgetPoint,b.order=k→b.power=pwr→b.threshold≤δ→2≤b.B→
      ∀ (n:Side)(c:Clip),Decent c b→∀β r l σ κ γ h a:ℝ,
      Start.Loan b l σ κ γ→l≤β→
      (4*Fintype.card PlaqAxes:ℝ)*(Start.overhead b*(‖β‖*C*b.threshold^5))≤a→
      0≤a→Real.exp γ-1≤a→∀(j L:ℕ)(q:ℝ)(S:Finset (Hub n)),
      let X:=actualPaperNativeRootedLaunch432 c b β r n
      NativeStartupPrefix432.Charged X.p X.J j L h a (X.F,X.K) ∧
      Standard X.p X.F j X.J.M ∧
      NativeBeauPrefix432.Ionic X.p L X.F ∧
      NativeHaroPrefix432.mintv S j X.J.M X.F ∧
      NativeStagePrefix432.Canonical q X j :=by
  obtain ⟨C,δ,hC,hδ,hδ1,H⟩:=NativeStartupPrefix432.actualPaperNativeRootedCharged432 k pwr
  refine ⟨C,δ,hC,hδ,hδ1,fun b hb hp hd hB n c hc β r l σ κ γ h a hLoan hl hRe ha hForce j L q S=>?_⟩
  have Hpair:=H b hb hp hd hB n c hc (β:ℂ) r l σ κ γ h a hLoan
    (by simpa using hl) (by simpa using hRe) (by simpa using ha) hForce
    (actualPaperNativeVanilla432 n) j L
  have hReal:=Hpair.1
  rw [NativeStartupPrefix432.actualPaperNativePhysicalStartLocusReal432] at hReal
  dsimp only
  exact ⟨hReal,actualPaperNativeRootedStartupTests432 c b β r q j L S⟩

end
end Paper
#print axioms Paper.actualPaperNativeRootedChargedLaunchTests432
