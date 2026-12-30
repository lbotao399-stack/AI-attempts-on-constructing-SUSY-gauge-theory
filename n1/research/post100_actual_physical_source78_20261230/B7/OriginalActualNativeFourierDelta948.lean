import OriginalActualNativeMeshKernel948
import OriginalActualNativeAliasBand948

set_option maxRecDepth 8000
set_option maxHeartbeats 600000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeFreeMatrix948
open ActualFiniteSU2OverlapU01 OriginalActualFreeDFT948
noncomputable section
variable (n:ℕ) [NeZero n]

def siteMesh (x:Site n) : Fin 4→Mesh n := fun i=>ZMod.finEquiv n (coord x i)

def forwardChar (b:Fin 4→Bool) (p q r s:Mesh n) (x:Site n) : ℂ :=
  ZMod.stdAddChar (-(siteMesh n x 0*p))*
  (ZMod.stdAddChar (-(siteMesh n x 1*q))*
  (ZMod.stdAddChar (-(siteMesh n x 2*r))*
  (ZMod.stdAddChar (-(siteMesh n x 3*s))*
    shiftPhase n b (siteMesh n x 0) (siteMesh n x 1) (siteMesh n x 2) (siteMesh n x 3))))

theorem nativeMesh_delta (j:Slot n) (x y z w:Mesh n) (a:Fin 4) (c:Fin 3) :
    nativeMesh n (Pi.single j 1) x y z w a c =
      if x=siteMesh n j.1 0 ∧ y=siteMesh n j.1 1 ∧ z=siteMesh n j.1 2 ∧
          w=siteMesh n j.1 3 ∧ a=j.2.1 ∧ c=j.2.2 then 1 else 0 := by
  rcases j with ⟨⟨jx,jy,jz,jw⟩,ja,jc⟩
  have he (v:Mesh n) (u:Fin n) : (ZMod.finEquiv n).symm v=u ↔ v=ZMod.finEquiv n u := by
    constructor
    · intro h
      rw [←h]
      simp
    · intro h
      rw [h]
      simp
  simp [nativeMesh,Pi.single_apply,Prod.mk.injEq,he,siteMesh,coord,and_assoc]

theorem meshTwist_eval (b:Fin 4→Bool) (f:MeshFields n) (x y z w:Mesh n) (a:Fin 4) (c:Fin 3) :
    meshTwist n b f x y z w a c=shiftPhase n b x y z w*f x y z w a c := rfl

/-- Actual native source delta transforms to the literal shifted
Fourier character at its true site, keeping only its spin/color. -/
theorem nativeAPDFT_delta (b:Fin 4→Bool) (p q r s:Mesh n) (j:Slot n) (a:Fin 4) (c:Fin 3) :
    nativeAPDFT n b (Pi.single j 1) p q r s a c =
      if a=j.2.1 ∧ c=j.2.2 then forwardChar n b p q r s j.1 else 0 := by
  unfold nativeAPDFT
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,meshDFT_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,meshTwist_eval,nativeMesh_delta]
  by_cases ha:a=j.2.1
  · by_cases hc:c=j.2.2
    · simp [ha,hc,ite_and,mul_ite,Finset.sum_ite_eq',forwardChar]
    · simp [ha,hc]
  · simp [ha]

end
end XuGap.OriginalActualNativeFreeMatrix948
#print axioms XuGap.OriginalActualNativeFreeMatrix948.nativeAPDFT_delta
