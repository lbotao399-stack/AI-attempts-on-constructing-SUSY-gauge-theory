import XuGap.NativeDonorSpinMatrix947
import XuGap.NativeActualSmoothBand947
namespace XuGap.NativeDonorBandBridge947
noncomputable section
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.NativeDonorSpinBridge947
open XuGap.NativeSmoothBandSpin947 XuGap.NativeActualSmoothBand947
open XuGap.NativeOverlapGradientSymbol947
abbrev Momentum:=Fin 4→ℝ

def bridgeCLM:Spin→L[ℂ]Spin:=
  ({toFun:=bridge
    map_add':=by intro a b;apply PiLp.ext;intro i;fin_cases i <;> simp [bridge,mul_add]
    map_smul':=by intro c v;apply PiLp.ext;intro i;fin_cases i <;> simp [bridge,mul_assoc,mul_left_comm,mul_comm]}:Spin→ₗ[ℂ]Spin).toContinuousLinearMap

def donorSlash (p:Momentum) (u:Spin):Spin:=∑ i:Fin 4,(p i:ℂ) • donorGamma i u

theorem bridge_slash (p:Momentum) (v:Spin):bridge (realSlash p v)=donorSlash p (bridge v):=by
  change bridgeCLM (realSlash p v)=_
  rw [realSlash_apply,map_sum]
  unfold donorSlash
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change (p i:ℂ) • bridge (gamma i v)=_
  rw [←bridge_gamma]

/-- Same literal graph scalar, actual centered alias vector and
original donor gamma matrices. Only the constant checked unitary
spin coordinate change is made. -/
def donorGraphOverlap (p:Momentum) (v:Spin):Spin:=
  ((graphEnergy p:ℝ):ℂ) • v+(Complex.I*((graphEnergy p:ℝ):ℂ)) • donorSlash p v

def donorSmoothBand (k:ℕ) (p:Momentum) (v:Spin):Spin:=by
  classical
  exact if p=0 then 0 else donorGraphOverlap (smoothBandWidth k p) v

theorem bridge_graphOverlap (p:Momentum) (v:Spin):
    bridge (graphOverlap p v)=donorGraphOverlap p (bridge v):=by
  unfold graphOverlap donorGraphOverlap
  change bridgeCLM (((graphEnergy p:ℝ):ℂ) • v+(Complex.I*((graphEnergy p:ℝ):ℂ)) • realSlash p v)=_
  rw [map_add,map_smul,map_smul]
  change ((graphEnergy p:ℝ):ℂ) • bridge v+(Complex.I*((graphEnergy p:ℝ):ℂ)) • bridge (realSlash p v)=_
  rw [bridge_slash]

theorem bridge_smoothBand (k:ℕ) (p:Momentum) (v:Spin):
    bridge (smoothBandOperator k p v)=donorSmoothBand k p (bridge v):=by
  unfold smoothBandOperator donorSmoothBand
  by_cases h:p=0
  · simp only [h,if_pos rfl,ContinuousLinearMap.zero_apply]
    exact bridgeCLM.map_zero
  · rw [if_neg h,if_neg h,bridge_graphOverlap]

end
end XuGap.NativeDonorBandBridge947
#print axioms XuGap.NativeDonorBandBridge947.bridge_slash
#print axioms XuGap.NativeDonorBandBridge947.bridge_graphOverlap
#print axioms XuGap.NativeDonorBandBridge947.bridge_smoothBand
