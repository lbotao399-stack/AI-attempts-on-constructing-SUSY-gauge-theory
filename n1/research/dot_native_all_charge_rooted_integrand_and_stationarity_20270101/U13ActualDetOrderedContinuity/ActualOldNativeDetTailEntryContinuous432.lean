import ActualOldNativeWindowDeterminantNumericalRole432
import ActualOldNativeInstalledDetLocalL1432
/-! True original own-window entries and determinant ordered
Rtilde E_u^n word are continuous for u≥0 at one fixed positive
stage floor. This is finite-word continuity, no limit exchange. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set Filter Topology
open XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPrincipalGramSpectral851
open scoped BigOperators Matrix
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeRtildeEntryContinuous432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix G G ℝ)).PosSemidef)(i j:G):
    ContinuousOn (fun u:ℝ=>actualRtilde A O u i j) (Ici 0):=by
  classical
  by_cases hi:i∈O.patch j
  · let P:=O.patch j
    let e:P↪G:=O.embed j
    let i0:P:=⟨i,hi⟩
    have hP:=actualOldNativePrincipalFloor432 A e m hA
    have h:=actualOldNativeShiftedInverseContinuousOn432 (A.submatrix e e) m hm hP i0 (O.index j)
    convert h using 1
    funext u
    simp only [actualRtilde,hi,dif_pos,actualLocalGram,actualWindow]
    have he:(A+u•(1:Matrix G G ℝ)).submatrix e e=A.submatrix e e+u•(1:Matrix P P ℝ):=by
      change A.submatrix e e+u•((1:Matrix G G ℝ).submatrix e e)=_
      rw [Matrix.submatrix_one e e.injective]
    change (((A+u•(1:Matrix G G ℝ)).submatrix e e)⁻¹) i0 (O.index j)=_
    rw [he]
  · have he:(fun u:ℝ=>actualRtilde A O u i j)=(fun _=>0):=by
      funext u
      exact actualExteriorColumn A O u j i hi
    rw [he]
    exact continuousOn_const
theorem actualOldNativeDetDefectEntryContinuous432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix G G ℝ)).PosSemidef)(i j:G):
    ContinuousOn (fun u:ℝ=>actualDefect A O u i j) (Ici 0):=by
  unfold actualDefect
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply ContinuousOn.sub _ continuousOn_const
  apply continuousOn_finset_sum
  intro k _
  exact (continuousOn_const.add (continuous_id.continuousOn.mul continuousOn_const)).mul
    (actualOldNativeRtildeEntryContinuous432 A O m hm hA k j)
theorem actualOldNativeDetOrderedWordContinuous432
    (E:ℝ→Matrix G G ℝ)(hE:∀i j,ContinuousOn (fun u:ℝ=>E u i j) (Ici 0))
    (i j:G)(k:ℕ)(w:Fin k→G):
    ContinuousOn (fun u:ℝ=>actualWindowOrderedWord432 (E u) i j k w) (Ici 0):=by
  induction k generalizing i with
  | zero=>exact hE i j
  | succ k ih=>
    change ContinuousOn (fun u:ℝ=>E u i (w 0)*actualWindowOrderedWord432 (E u) (w 0) j k (fun a=>w a.succ)) (Ici 0)
    exact (hE i (w 0)).mul (ih (w 0) (fun a=>w a.succ))
theorem actualOldNativeDetWindowWordContinuous432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix G G ℝ)).PosSemidef)(i x:G)(k:ℕ)(w:Fin k→G):
    ContinuousOn (fun u:ℝ=>actualFirstWindowResolventWord432 A O u i x k w) (Ici 0):=by
  exact (actualOldNativeRtildeEntryContinuous432 A O m hm hA i x).mul
    (actualOldNativeDetOrderedWordContinuous432 (fun u=>actualDefect A O u)
      (actualOldNativeDetDefectEntryContinuous432 A O m hm hA) x i k w)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRtildeEntryContinuous432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetDefectEntryContinuous432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetOrderedWordContinuous432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowWordContinuous432
