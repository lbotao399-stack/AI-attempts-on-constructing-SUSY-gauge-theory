import ActualOldRawCanonicalSignedSiteGeometry432
import OriginalActualNativeSignedPathStokes948

/-! Actual true straight positive length-L connector versus
negative reversed physical stored edge path. Endpoints and
actual group products, no shortest torus path substitution.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldRawStraightReverseTransport432(U:Config n)(x:Site n)(i:Fin 4)(L:ℕ):
    signedTransport U (endSigned x (List.replicate L (.inl i)))
      (List.replicate L (.inr i))=
    (signedTransport U x (List.replicate L (.inl i)))⁻¹:=by
  induction L with
  | zero=>simp [signedTransport,endSigned]
  | succ L ih=>
    have he:List.replicate (L+1) (.inl i)=
      List.replicate L (.inl i)++[.inl i]:=by simp [List.replicate_succ']
    rw [he,endSigned_append,signedTransport_append]
    simp [endSigned,signedTransport,stepEnd,stepUnit,List.replicate_succ,
      retreatAdvanceCancel,ih,mul_inv_rev]

/-- The negative line starts at the exact physical old
positive terminal and ends at its source. -/
theorem actualOldRawStraightReverseEndpoint432(x:Site n)(i:Fin 4)(L:ℕ):
    endSigned (endSigned x (List.replicate L (.inl i))) (List.replicate L (.inr i))=x:=by
  induction L with
  | zero=>rfl
  | succ L ih=>
    have he:List.replicate (L+1) (.inl i)=
      List.replicate L (.inl i)++[.inl i]:=by simp [List.replicate_succ']
    rw [he,endSigned_append]
    simp [endSigned,stepEnd,List.replicate_succ,retreatAdvanceCancel,ih]

end
end Step17Source.Occupied.Marked
