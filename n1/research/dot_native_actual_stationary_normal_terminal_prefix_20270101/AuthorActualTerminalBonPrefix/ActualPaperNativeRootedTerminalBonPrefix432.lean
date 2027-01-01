import ActualPaperNativeRootedBranchCapPrefix432
import YM.CF.Thera.Jolt
/-!
The actual physical terminal payment and holomorphic film clauses of
Stage.Branch.Bon, with literal Vale.Palm clock and Month.boot inputs.
No assertion about the remaining can/late/prices/pilots service fields
or the recursive interacting certified step.
-/
namespace Paper.NativeStartupPrefix432
open YM YM.CF YM.CF.Cube YM.CF.SU YM.CF.Thera YM.CF.Cascade YM.CF.Scree YM.CF.Skye YM.Lattice YM.RG YM.Wilson YM.WilsonStartup Filter
open scoped Classical BigOperators Topology Paper.NativeMewPrefix432
noncomputable section
set_option maxHeartbeats 1000000
def billX(L:Side):ℝ:=SU.group.slopeConstant*Real.log L.val
def hat(L:Side)(b:ℝ)(i:ℕ):ℝ:=b+i*billX L
theorem actualPaperNativeHatStep432(L:Side)(x:ℝ)(i:ℕ):
    hat L x (i+1)=YM.Pressure.betaF SU.group (hat L x i) L:=by
  unfold hat YM.Pressure.betaF billX
  push_cast
  ring
theorem actualPaperNativeHatBefore432(L:Side)(x:ℝ)(i:ℕ):x≤hat L x i:=by
  have hp:0≤billX L:=mul_nonneg (Gauge.slopeConstant_pos yet_one).le
    (Real.log_nonneg (by exact_mod_cast L.property))
  unfold hat
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hp)
/-- For the whole unbounded clock family, the physical terminal
startup satisfies both exact cap and film clauses once the real base
clock is large. The boot row is exactly original Month.boot at k. -/
theorem actualPaperNativeRootedTerminalBonPrefix432(c:Clip)(hc:c.direct≤1)(r:ℝ)(hr:0<r)(L:Side):
    ∀ᶠ x:ℝ in atTop,∀k:ℕ,∀b:BudgetPoint,
      b.threshold=YM.Pressure.temp (hat L x k)∧
      b.B=YM.Pressure.radiusB (hat L x k)∧b.supportExponent=1∧b.power=2∧b.order=6→
      ∀(n:Side)(I:Interest n)(j:ℕ)(h:ℝ),
      (∀z:ℂ,enters (hat L x k) z→
        Both (Charged b I j L.val h (dleaf L (hat L x k)/1000))
          (actualPaperNativePhysicalSmoothStart432 (n:=n) c b r z) ∧
        (z.im=0→(actualPaperNativePhysicalSmoothStart432 (n:=n) c b r z).2=0)) ∧
      (∀S:Set ℂ,IsOpen S→∀ f:ℂ→ℂ,(∀z∈S,enters (hat L x k) (f z))→
        DifferentiableOn ℂ f S→HoloCorr S
          (actualPaperNativePhysicalSmoothStart432 (n:=n) c b r ∘ f)):=by
  obtain ⟨x0,h0⟩:=eventually_atTop.mp (actualPaperNativeRootedBranchCap432 c hc r hr L)
  filter_upwards [eventually_ge_atTop x0] with x hx
  intro k b hb n I j h
  obtain ⟨ht,hB,ha,hp,ho⟩:=hb
  constructor
  · intro z hz
    exact h0 _ (hx.trans (actualPaperNativeHatBefore432 L x k)) b ha ho hp ht hB n I j h z hz
  · intro S hS f _ hf
    exact actualPaperNativePhysicalStartHolo432 c b r S f hS hf
end
end Paper.NativeStartupPrefix432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativeHatStep432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativeHatBefore432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativeRootedTerminalBonPrefix432
