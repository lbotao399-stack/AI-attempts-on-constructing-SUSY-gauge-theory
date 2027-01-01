import ActualOldNativePhysicalColorBlockTraceGauge432
import ActualOldNativeDetWindowColorEquiv432
import ActualOldNativeColorWindowScalarPullback432
import ActualOldNativeInstalledDetLocalL1432
/-! Actual original midpoint-window grouped determinant diagonal
under a genuine per-physical-link SU(2) gauge. The exact retained
physical link×Fin3 equivalence reindexes the SAME principal inverse.
Full selected physical Gram conjugacy on that patch is explicit;
the exact local trace is not a separate global trace. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open Matrix MeasureTheory Set
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col" => Link N.val×Fin 3
variable (L:ℕ)(r:ℝ)(e:Link N.val)
local notation "Q" => actualOldNativeDetPhysicalLinkWindow432 L r e
local instance : DecidableEq Q:=Classical.decEq _
def actualOldNativeDetPhysicalPatchEmbedding432:Q×Fin 3↪Col:=
  ⟨fun x=>(x.1.val,x.2),by intro i j h;exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x:Col=>x.2) h)⟩
def actualOldNativeDetPhysicalPatchCenter432:Q:=
  ⟨e,(actualOldNativeDetWindowAllColor432 L r e e 0 0).1 (actualOldNativeDetWindowCenter432 L r (e,0))⟩
local notation "a" => actualOldNativeDetPhysicalPatchEmbedding432 L r e
local notation "i0" => actualOldNativeDetPhysicalPatchCenter432 L r e

theorem actualOldNativeDetPhysicalPatchDiag432(A:Matrix Col Col ℝ)(m u:ℝ)(hm:0<m)(hu:0≤u)
    (hA:(A-m•(1:Matrix Col Col ℝ)).PosSemidef)(c:Fin 3):
    actualOldNativeDetWindowResolventDiag432 L r A u (e,c)=
      (A.submatrix a a+u•(1:Matrix (Q×Fin 3) (Q×Fin 3) ℝ))⁻¹ (i0,c) (i0,c):=by
  classical
  let P:=actualOldNativeDetWindowPatch432 L r (e,c)
  let ar:P↪Col:=⟨Subtype.val,Subtype.val_injective⟩
  let E:Q×Fin 3≃P:=(actualOldNativeDetWindowColorEquiv432 L r e c).symm
  let q0:P:=⟨(e,c),actualOldNativeDetWindowCenter432 L r (e,c)⟩
  let C:=((A+u•(1:Matrix Col Col ℝ)).submatrix ar ar)
  have hf:=actualOldNativePrincipalFloor432 (A+u•(1:Matrix Col Col ℝ)) ar (m+u)
    (actualOldNativeShiftedFloor432 A m u hA)
  have hC:C.PosDef:=actualOldNativePositiveFloorPosDef432 C (m+u) (by linarith) hf
  have hInv:=actualOldNativeMatrixReindexInv432 C E hC.isUnit
  have hEq:C.submatrix E E=A.submatrix a a+u•(1:Matrix (Q×Fin 3) (Q×Fin 3) ℝ):=by
    have ha:(fun p:Q×Fin 3=>ar (E p))=a:=by funext p; rfl
    change (A+u•(1:Matrix Col Col ℝ)).submatrix (fun p=>ar (E p)) (fun p=>ar (E p))=_
    rw [ha]
    change A.submatrix a a+u•((1:Matrix Col Col ℝ).submatrix a a)=_
    rw [Matrix.submatrix_one a (a).injective]
  have hq:E (i0,c)=q0:=by apply Subtype.ext; rfl
  unfold actualOldNativeDetWindowResolventDiag432
  change C⁻¹ q0 q0=_
  rw [←hEq,hInv,Matrix.submatrix_apply,hq]

theorem actualOldNativeDetWindowLocalGaugeTrace432
    (A A':Matrix Col Col ℝ)(g:Link N.val→SU2)(m u:ℝ)(hm:0<m)(hu:0≤u)
    (hA:(A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hA':(A'-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hCov:A'.submatrix a a=actualOldNativePhysicalColorBlock432 (fun x:Q=>g x.val)*
      (A.submatrix a a)*(actualOldNativePhysicalColorBlock432 (fun x:Q=>g x.val))ᵀ):
    ∑c:Fin 3,actualOldNativeDetWindowResolventDiag432 L r A' u (e,c)=
      ∑c:Fin 3,actualOldNativeDetWindowResolventDiag432 L r A u (e,c):=by
  simp_rw [actualOldNativeDetPhysicalPatchDiag432 L r e A' m u hm hu hA',
    actualOldNativeDetPhysicalPatchDiag432 L r e A m u hm hu hA]
  exact actualOldNativePhysicalColorBlockShiftedTrace432 (fun x:Q=>g x.val)
    (A.submatrix a a) (A'.submatrix a a) hCov m u hm hu
    (actualOldNativePrincipalFloor432 A a m hA) i0
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetPhysicalPatchDiag432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowLocalGaugeTrace432
