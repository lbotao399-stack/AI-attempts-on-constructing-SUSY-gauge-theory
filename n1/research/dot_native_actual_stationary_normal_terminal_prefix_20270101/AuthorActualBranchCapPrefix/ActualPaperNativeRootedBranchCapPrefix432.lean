import ActualPaperNativeRootedChargedPrefix432
import ActualPaperNativeRootedPhysicalRate432
import YM.SectorNext.LARGE_FIELD_REMAINDERS.Delay
namespace Paper.NativeStartupPrefix432
open YM YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Cascade YM.CF.SU YM.SectorNext.Remainder YM.RG YM.Lattice YM.WilsonStartup YM.WilsonStartup.Timing Filter Real
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000
/-- Literal Stage.API analytic payment rectangle, with exact source
body over the actual physical coupling. -/
def strip (x : ℝ) := x/(1+Real.log x)^30
def enters (y : ℝ) (b : ℂ) : Prop := 53/100*y ≤ b.re ∧ b.re ≤ 7/4*y ∧ |b.im| ≤ 3*strip y
/-- Literal Sere.Gilt dleaf prefix using the native original
SectorNext.Remainder.Scales.g (full original Delay module imported). -/
abbrev dleaf (L:Side)(x:ℝ):ℝ:=Scales.g SU.group L x * YM.Pressure.temp x
theorem actualPaperNativeDleafShift432(L:Side)(x:ℝ):
    dleaf L x=
      (Real.sqrt (x+SU.group.slopeConstant*Real.log L.val))⁻¹*YM.Pressure.temp x:=rfl
/-- Actual enters tube lies in the payment rectangle with real part at
least x/2 and both coordinate magnitudes at most 2x for x large. -/
theorem actualPaperNativeEntersRect432:
    ∀ᶠ x:ℝ in atTop,∀z:ℂ,enters x z→x/2≤z.re ∧ ‖z.re‖≤2*x ∧ ‖z.im‖≤2*x:=by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with x hx hx0
  intro z hz
  have hRe:0≤z.re:=by linarith [hz.1]
  have hden: (2:ℝ)^30≤(1+Real.log x)^30:=pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hpos:0<(1+Real.log x)^30:=by positivity
  have hIm:3*strip x≤2*x:=by
    unfold strip
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_le_mul_of_nonneg_right (show (3:ℝ)≤(1+Real.log x)^30 by norm_num at hden ⊢;linarith) hx0.le]
  refine ⟨by linarith [hz.1],?_,(by simpa [Real.norm_eq_abs] using hz.2.2.trans hIm)⟩
  rw [Real.norm_of_nonneg hRe]
  linarith [hz.2.1]
/-- Numerical cap of the actual physical Branch.start, uniformly every
doubled period and every matching Month.boot budget. Constants fixed
before choosing any physical terminal time. -/
theorem actualPaperNativeRootedBranchCap432(c:Clip)(hc:c.direct≤1)(r:ℝ)(hr:0<r)(L:Side):
    ∀ᶠ x:ℝ in atTop,∀b:BudgetPoint,b.supportExponent=1→b.order=6→b.power=2→
      b.threshold=YM.Pressure.temp x→b.B=YM.Pressure.radiusB x→
      ∀(n:Side)(I:Interest n)(j:ℕ)(h:ℝ)(z:ℂ),enters x z→
      Both (Charged b I j L.val h (dleaf L x/1000))
        (actualPaperNativePhysicalSmoothStart432 (n:=n) c b r z) ∧
        (z.im=0→(actualPaperNativePhysicalSmoothStart432 (n:=n) c b r z).2=0):=by
  obtain ⟨C,δ,hC,hδ,hδ1,hCharged⟩:=actualPaperNativeRootedCharged432 6 2
  let d:=SU.group.slopeConstant*Real.log L.val
  filter_upwards [actualPaperNativeRootedPhysicalRate432 1 C (1/1000) d hC (by norm_num),
    actualPaperNativeEntersRect432,
    Real.tendsto_log_atTop.eventually (Timing.cut c),
    Real.tendsto_log_atTop.eventually (Timing.shrinking.eventually (ge_mem_nhds hδ)),
    Real.tendsto_log_atTop.eventually (Timing.nballs.eventually_ge_atTop 2),
    eventually_gt_atTop (0:ℝ)] with x hPay hRect hCut hSmall hB hx
  intro b ha hb hp ht hR n I j h z hz
  have he:=Real.exp_log hx
  have hTemp:YM.Pressure.temp x=Timing.temp (Real.log x):=by rw [←he,actualPaperNativeTempExp432,Real.log_exp]
  have hRadius:YM.Pressure.radiusB x=Timing.balls (Real.log x):=by rw [←he,actualPaperNativeRadiusExp432,Real.log_exp]
  have hcB:2≤b.B:=by rw [hR,hRadius];exact hB
  have hDecent:Decent c b:=⟨hc,hcB,by rw [ht,hTemp,hR,hRadius];exact hCut⟩
  have hδ':b.threshold≤δ:=by rw [ht,hTemp];exact hSmall
  obtain ⟨hL,hForce,hReg⟩:=hPay b ha ht hR
  obtain ⟨hzL,hzRe,hzIm⟩:=hRect z hz
  rw [actualPaperNativeDleafShift432]
  refine ⟨hCharged b hb hp hδ' hcB n c hDecent z r (x/2) _ _ _ h _ hL hzL ?_ ?_ ?_ I j L.val,?_⟩
  · simpa [d,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hReg z.re hzRe
  · simpa [d,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hReg z.im hzIm
  · simpa [d,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hForce
  · intro hz0
    exact actualPaperNativePhysicalStartReal432 c b r z hz0
end
end Paper.NativeStartupPrefix432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativeDleafShift432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativeEntersRect432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativeRootedBranchCap432
