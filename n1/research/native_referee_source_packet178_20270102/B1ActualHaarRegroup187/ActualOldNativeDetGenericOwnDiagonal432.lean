import ActualOldNativePhysicalWindowResidualUnified432
/-! The exact original own-window diagonal written directly in its
principal subtype. This is a generic readback of original definitions,
not a separately selected inverse or new local logarithm. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualPrincipalGramSpectral851
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeDetGenericOwnDiagonal432(A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(q:G):
    actualRtilde A O u q q=
      (((A+u•(1:Matrix G G ℝ)).submatrix (fun x:O.patch q=>x.val) (fun x:O.patch q=>x.val))⁻¹)
        ⟨q,O.center q⟩ ⟨q,O.center q⟩:=by
  unfold actualRtilde
  rw [dif_pos (O.center q)]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetGenericOwnDiagonal432
