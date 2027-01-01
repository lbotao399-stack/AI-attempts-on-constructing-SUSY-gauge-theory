import ActualPaperNativeRootedCanonicalPrefix432
import ActualPaperNativeRootedCanonicalWaveOnly432

/-! Same original rooted launch, tested by the literal Stage.API
source-prefix tests. No claim of full original Stage.API coimport. -/
namespace Paper.NativeStagePrefix432
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.CF.Scroll YM.CF.Tap YM.CF.Rush YM.CF.SU YM.CF.Paige YM.CF.Spire YM.Lattice YM.RG YM.Wilson YM.WilsonStartup YM.Bloch YM.Laurent Matrix Finset Filter
noncomputable section
set_option maxHeartbeats 800000
variable {n:Side}

theorem actualNativeCanonicalGauge432(c:Clip)(β:ℝ)(b:BudgetPoint)(q:ℝ):
    gaugeTest q (actualPaperNativeLocusRegArray432 (n:=n) c β) b=0:=by
  unfold gaugeTest
  rw [actualPaperNativeRootedGaugeDirectionalZero432 c β b (transverse q),mul_zero]

theorem actualNativeRootedLaunchCanonical432(c:Clip)(b:BudgetPoint)(β r q:ℝ)(k:ℕ):
    Canonical q (actualPaperNativeRootedLaunch432 c b β r n) k:=by
  exact ⟨actualNativeCanonicalGauge432 c β b q,
    actualNativeCanonicalWave432 c β q k actualPaperNativeBabyM432⟩

end
end Paper.NativeStagePrefix432
#print axioms Paper.NativeStagePrefix432.actualNativeCanonicalGauge432
#print axioms Paper.NativeStagePrefix432.actualNativeRootedLaunchCanonical432
