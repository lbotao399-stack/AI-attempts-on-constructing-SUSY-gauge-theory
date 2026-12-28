import D4Bridge.CurrentStress
import XuGap.ChartAssembly

/-! The tensor label uses the actual even slot. This follows from the two
charge actions, the parity of the original current, and the projection. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (F : PointMultiplet S V τ)

theorem current_even (κ : ℝ) (f : τ) (x y : SpinSlot) :
    F.smear f true (currentStress F κ x y) = 0 := by
  simp only [currentStress,currentPair,map_smul,map_add,map_sub,F.hQ,F.hbar,F.hd,F.hJ,
    Bool.not_true,Bool.not_false,if_true,map_zero,sub_zero,add_zero,smul_zero]

theorem fz_even (κ : ℝ) (f : τ) (x y : SpinSlot) :
    F.smear f true (fzStress F κ x y) = 0 := by
  simp only [fzStress,map_add,map_smul,traceCorrection,map_sub,map_neg,current_even,
    sub_zero,add_zero,neg_zero,smul_zero]

theorem fz_tensor_even (κ : ℝ) (l : ℂ) (f : τ) (x y z : SpinSlot) :
    F.smear f true (F.tensor (fzStress F κ) κ l x y z) = 0 := by
  have a : tensorMap (F.smear f true) (F.rightHook.stress (fzStress F κ)) = 0 := by
    funext i j k
    simp [tensorMap,HookFrame.stress,PointMultiplet.rightHook,F.hd,fz_even]
  have b : tensorMap (F.smear f true) F.rightHook.axial = 0 := by
    funext i j k
    simp [tensorMap,HookFrame.axial,PointMultiplet.rightHook,F.hd,F.hJ]
  change tensorMap (F.smear f true) (F.tensor (fzStress F κ) κ l) x y z = _
  rw [PointMultiplet.tensor,PointMultiplet.rawTensor,hookProject_map,hookRaw_map,a,b]
  simp [hookProject,hookSkew,spinTrace,hookRaw,hookStar,hookExterior]

def stressReading (κ : ℝ) (l : ℂ) (p : TripleIndex) :=
  cartesian (F.tensor (fzStress F κ) κ l) p.1 p.2.1 p.2.2

theorem stress_even (κ : ℝ) (l : ℂ) (p : TripleIndex) :
    ∀ t, F.smear t true (stressReading F κ l p) = 0 := by
  intro f
  exact cartesian_zero (F.smear f true) _ (fz_tensor_even F κ l f) _ _ _

#print axioms XuGap.NativeSchwartz.current_even
#print axioms XuGap.NativeSchwartz.fz_even
#print axioms XuGap.NativeSchwartz.fz_tensor_even
#print axioms XuGap.NativeSchwartz.stressReading
#print axioms XuGap.NativeSchwartz.stress_even
end XuGap.NativeSchwartz
