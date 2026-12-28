import XuGap.ActualWindowWaveTimeIBP
import XuGap.ActualWindowCapScaledGenerator
import XuGap.ActualCoreEqRawWindows
import XuGap.ActualConjugateSpaceTest

noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace SchwartzMap ComplexConjugate
namespace XuGap

def actualTimeDiffTest (f : SpaceTest) : SpaceTest := Complex.I • SchwartzMap.pderivCLM ℂ (axis 0) f

theorem actualTimeDiffTest_support (f : SpaceTest) :
    tsupport ⇑(actualTimeDiffTest f) ⊆ tsupport ⇑f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  apply hx
  rw [actualTimeDiffTest,SchwartzMap.smul_apply,SchwartzMap.pderivCLM_apply,
      fderiv_of_not_mem_tsupport ℝ h,ContinuousLinearMap.zero_apply,smul_zero]

theorem actualTimeDiffTest_compact (f : SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) :
    HasCompactSupport (⇑(actualTimeDiffTest f):Momentum→ℂ) :=
  hf.of_isClosed_subset isClosed_closure (actualTimeDiffTest_support f)

namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
variable (i : ι) (e : ℝ) (he:0<e) (a:ℂ) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ))

include he hf in
theorem actualScaledRead_time_raw (j k : ℕ) (v : H) :
    let Q:=(↑(e⁻¹):ℂ) • X.fields.susy.P 0
    let F:=a • (X.fields.smear i (actualScaleProfile e f)).act
    let F' :=a • (X.fields.smear i (actualScaleProfile e (actualTimeDiffTest f))).act
    actualEnergyWindow S e j ((Q*F-F*Q) (actualRawWindowCore S e k v)) =
      actualEnergyWindow S e j (F' (actualRawWindowCore S e k v)) := by
  let E:=e*(2+(j:ℝ)+k)
  let D:=a • physicalPoint (X.fields.form i) E 0
  let Y (x:Momentum):=actualWindowWave S e j x*D*actualWindowWave S e k (-x)
  let A:=S.read (actualWindowEnergyCap e j)
  let B:=S.read (actualWindowEnergyCap e k)
  let M:=∫ x,f x • Y x
  let Q:=(↑(e⁻¹):ℂ) • X.fields.susy.P 0
  let F:=a • (X.fields.smear i (actualScaleProfile e f)).act
  let F':=a • (X.fields.smear i (actualScaleProfile e (actualTimeDiffTest f))).act
  have hE:0≤E:=by unfold E; positivity
  have hj:e*(j+2)≤E:=mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) k]) he.le
  have hk:e*(k+2)≤E:=mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) j]) he.le
  have hM (u:H) : M u=actualEnergyWindow S e j (F (actualRawWindowCore S e k u)) :=
    actualPointWindow_sample X i e E he hE j k hj hk a f hf u
  have hN : (∫ x,actualTimeDiffTest f x • Y x) v=actualEnergyWindow S e j
      (F' (actualRawWindowCore S e k v)) :=
    actualPointWindow_sample X i e E he hE j k hj hk a (actualTimeDiffTest f)
      (actualTimeDiffTest_compact f hf) v
  have h:=congrArg (fun K:H→L[ℂ] H=>K v) (actualWindowWave_time_ibp S e he j k D f)
  change A (M v)-M (B v)=(∫ x,actualTimeDiffTest f x • Y x) v at h
  rw [hM,hM,hN] at h
  change actualEnergyWindow S e j ((Q*F-F*Q) (actualRawWindowCore S e k v)) =
    actualEnergyWindow S e j (F' (actualRawWindowCore S e k v))
  simp only [LinearMap.sub_apply,Module.End.mul_apply,Submodule.coe_sub,map_sub]
  rw [show actualEnergyWindow S e j (Q (F (actualRawWindowCore S e k v))) =
      A (actualEnergyWindow S e j (F (actualRawWindowCore S e k v))) from
      actualWindow_scaledP_commute X e he j _,
      show Q (actualRawWindowCore S e k v) = actualRawWindowCore S e k (B v) from
        (actualRawWindowCore_scaledP X e he k v).symm]
  exact h

#print axioms XuGap.actualTimeDiffTest_support
#print axioms XuGap.actualTimeDiffTest_compact
#print axioms XuGap.ActualUltraPreHilbert.actualScaledRead_time_raw
end ActualUltraPreHilbert
end XuGap
