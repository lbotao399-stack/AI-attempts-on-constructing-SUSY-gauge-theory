import XuGap.ActualStationaryReflectedPath948
import XuGap.ActualStationaryPhysicalBandHaar948
import XuGap.ActualNativeColorMatrix

/-! Scalar entry read of the actual spin-color product, with
continuous linear read commuting with absolute lifted-kernel sum.
No extra color factor or arbitrary source observer. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedKernelEntries948
open scoped BigOperators InnerProductSpace Matrix
open Matrix
open XuGap.MagneticSpin947 XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeColorMatrix XuGap.ActualNativeBandHaar XuGap.ActualNativeBandOperatorMoments

def entryRead (a b:CIndex):COp→L[ℂ]ℂ:=
  ({toFun:=fun A=>colorEntry A a b
    map_add':=fun A B=>colorEntry_add A B a b
    map_smul':=by intro c A; simp [colorEntry,inner_smul_right]}:COp→ₗ[ℂ]ℂ).mkContinuous 1
    (fun A=>by simpa using colorEntry_norm A a b)

theorem entryRead_apply (a b:CIndex) (A:COp):entryRead a b A=colorEntry A a b:=rfl

theorem colorEntry_tsum {α:Type*} (f : α → COp) (hf:Summable f) (a b:CIndex):
    colorEntry (∑' r,f r) a b=∑' r,colorEntry (f r) a b := by
  exact (entryRead a b).map_tsum hf

theorem spin_color_entry (A:SOp) (U:Matrix (Fin 3) (Fin 3) ℂ) (a b:CIndex):
    colorEntry (spinLift A*colorLift U) a b=U a.1 b.1 * entryCLM a.2 b.2 A := by
  unfold colorEntry
  rw [colorBasis_inner,ContinuousLinearMap.mul_apply,spinLift_apply,colorLift_apply]
  have he:(∑ j:Fin 3,U a.1 j • colorBasis b j)=U a.1 b.1 • basisSpin b.2:=by
    rw [Finset.sum_eq_single b.1]
    · rw [colorBasis_apply,if_pos rfl]
    · intro j _ h; rw [colorBasis_apply,if_neg h,smul_zero]
    · simp
  rw [he,map_smul]
  rw [entryCLM_apply]
  simp

end XuGap.ActualStationaryReflectedKernelEntries948
end
#print axioms XuGap.ActualStationaryReflectedKernelEntries948.entryRead_apply
#print axioms XuGap.ActualStationaryReflectedKernelEntries948.colorEntry_tsum
#print axioms XuGap.ActualStationaryReflectedKernelEntries948.spin_color_entry
