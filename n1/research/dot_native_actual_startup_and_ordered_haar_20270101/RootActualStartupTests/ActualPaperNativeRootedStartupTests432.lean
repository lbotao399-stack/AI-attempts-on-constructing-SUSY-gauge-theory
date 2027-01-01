import ActualPaperNativeRootedCanonicalJoined432

/-! Source-prefix startup tests wired to a single literal original native
GramM launch. All conditions use its actual p,F and J.M, not independent
witness arrays. This is not the complete original Stage.API coimport. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.CF.Scroll YM.CF.Tap YM.CF.Rush YM.CF.SU YM.CF.Paige YM.CF.Spire YM.Lattice YM.RG YM.Wilson YM.WilsonStartup YM.Bloch YM.Laurent Matrix Finset Filter
noncomputable section
set_option maxHeartbeats 800000
variable {n:Side}

theorem actualPaperNativeRootedStartupTests432
    (c:Clip)(b:BudgetPoint)(β r q:ℝ)(k L:ℕ)(S:Finset (Hub n)):
    let X:=actualPaperNativeRootedLaunch432 c b β r n
    Standard X.p X.F k X.J.M ∧
      NativeBeauPrefix432.Ionic X.p L X.F ∧
      NativeHaroPrefix432.mintv S k X.J.M X.F ∧
      NativeStagePrefix432.Canonical q X k:=by
  dsimp only
  exact ⟨actualPaperNativeRootedStandard432 c β b k actualPaperNativeBabyM432,
    NativeBeauPrefix432.actualRootedIonicPrefix432 c β b L k actualPaperNativeBabyM432,
    NativeHaroPrefix432.actualRootedMintPrefix432 c β S k actualPaperNativeBabyM432,
    NativeStagePrefix432.actualNativeRootedLaunchCanonical432 c b β r q k⟩

end
end Paper
#print axioms Paper.actualPaperNativeRootedStartupTests432
