import ActualOldNativeInstalledDetLocalLog432
import ActualOldNativeSameWindowResolventL1432
/-! Integrability of the exact physical local determinant pair
from the true selected and same-tag flat positive floors.
No global uniform m→0 assumption: m is positive at this stage. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col" => Link N.val×Fin 3
theorem actualOldNativePrincipalFloor432 {I J:Type}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]
    (A:Matrix I I ℝ)(e:J↪I)(m:ℝ)(hA:(A-m•(1:Matrix I I ℝ)).PosSemidef):
    (A.submatrix e e-m•(1:Matrix J J ℝ)).PosSemidef:=by
  have h1:((A-m•(1:Matrix I I ℝ)).submatrix e e)=A.submatrix e e-m•(1:Matrix J J ℝ):=by
    change A.submatrix e e-m•((1:Matrix I I ℝ).submatrix e e)=_
    rw [Matrix.submatrix_one e e.injective]
  exact h1 ▸ hA.submatrix e
theorem actualOldNativeDetLocalDiagDiffL1432
    (L:ℕ)(r:ℝ)(A Aflat:Matrix Col Col ℝ)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hF:(Aflat-m•(1:Matrix Col Col ℝ)).PosSemidef)(q:Col):
    IntegrableOn (fun u:ℝ=>actualOldNativeDetWindowResolventDiag432 L r Aflat u q-
      actualOldNativeDetWindowResolventDiag432 L r A u q) (Ioi 0):=by
  classical
  let P:=actualOldNativeDetWindowPatch432 L r q
  let e:P↪Col:=⟨Subtype.val,Subtype.val_injective⟩
  let q0:P:=⟨q,actualOldNativeDetWindowCenter432 L r q⟩
  have hpA:=actualOldNativePrincipalFloor432 A e m hA
  have hpF:=actualOldNativePrincipalFloor432 Aflat e m hF
  have h:=actualOldNativeSameWindowResolventDiffL1432 (Aflat.submatrix e e) (A.submatrix e e) m hm hpF hpA q0 q0
  convert h using 1
  funext u
  unfold actualOldNativeDetWindowResolventDiag432
  change (((Aflat+u•(1:Matrix Col Col ℝ)).submatrix e e)⁻¹) q0 q0-
      (((A+u•(1:Matrix Col Col ℝ)).submatrix e e)⁻¹) q0 q0=_
  have he (D:Matrix Col Col ℝ):(D+u•(1:Matrix Col Col ℝ)).submatrix e e=
      D.submatrix e e+u•(1:Matrix P P ℝ):=by
    change D.submatrix e e+u•((1:Matrix Col Col ℝ).submatrix e e)=_
    rw [Matrix.submatrix_one e e.injective]
  rw [he,he]
  rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePrincipalFloor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetLocalDiagDiffL1432
