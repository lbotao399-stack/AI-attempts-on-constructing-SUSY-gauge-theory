import ActualPortTargetProperShapeGauge432
/-! Actual proper shape target matrix gauge pull is a measurable
equivalence preserving actual doubled Haar. Full totalized Bochner
substitution therefore applies to an arbitrary literal whole
marked integrand (no fake independent gauge draw). -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.SU YM.Lattice YM.Wilson MeasureTheory
noncomputable section
set_option maxHeartbeats 800000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩

def actualPortNativePullEquiv432(N:Side)(s:Signed)(t:Site N):Bkg N≃ᵐ Bkg N where
  toFun:=pull s t
  invFun:=pull s⁻¹ (-(s⁻¹).act t)
  left_inv U:=by
    rw [pull_pull,mul_inv_cancel]
    have h:affine s t (-(s⁻¹).act t)=0:=by
      unfold affine
      rw [Signed.act_neg,s.act_inv]
      exact neg_add_cancel _
    rw [h,pull_id]
  right_inv U:=by
    rw [pull_pull,inv_mul_cancel]
    have h:affine s⁻¹ (-(s⁻¹).act t) t=0:=by
      unfold affine
      exact add_neg_cancel _
    rw [h,pull_id]
  measurable_toFun:=(Wilson.continuous_pull s t (G:=SU.group)).measurable
  measurable_invFun:=(Wilson.continuous_pull s⁻¹ (-(s⁻¹).act t) (G:=SU.group)).measurable

def actualPortTargetProperShapeGaugeEquiv432(N:Side)(a:Shape):
    TargetNativeGaugeField (N*2)≃ᵐ TargetNativeGaugeField (N*2):=
  (actualPortGaugeMeasurableEquiv432 (N*2)).symm.trans
    ((actualPortNativePullEquiv432 (N*2) a.s (wrap (N*2) (2 • a.t))).trans
      (actualPortGaugeMeasurableEquiv432 (N*2)))

theorem actualPortTargetProperShapeGaugeEquivApply432(N:Side)(a:Shape)(V:TargetNativeGaugeField (N*2)):
    actualPortTargetProperShapeGaugeEquiv432 N a V=actualPortTargetProperShapeGauge432 N a V:=rfl

theorem actualPortTargetShapeGaugeIntegral432(N:Side)(a:Shape)(F:TargetNativeGaugeField (N*2)→ℂ):
    (∫V,F (actualPortTargetProperShapeGauge432 N a V) ∂actualPortTargetGaugeMeasureLight432 (N*2))=
      ∫V,F V ∂actualPortTargetGaugeMeasureLight432 (N*2):=by
  have h:MeasurePreserving (actualPortTargetProperShapeGaugeEquiv432 N a)
      (actualPortTargetGaugeMeasureLight432 (N*2)) (actualPortTargetGaugeMeasureLight432 (N*2)):=
    actualPortTargetShapeGaugeHaar432 N a
  exact h.integral_comp' F
end
end Paper
#print axioms Paper.actualPortTargetShapeGaugeIntegral432
