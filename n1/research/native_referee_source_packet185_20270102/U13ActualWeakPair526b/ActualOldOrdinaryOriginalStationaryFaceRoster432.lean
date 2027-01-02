import ActualOldOrdinaryOriginalStationarySwapRoster432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeAdditiveAxialCurl851
variable {N:ℕ}[NeZero N]
set_option maxHeartbeats 500000

def actualOldOrdinaryStationaryStepSign432 : Step→ℤ
  | .inl _=>1
  | .inr _=>-1
theorem actualOldOrdinaryStationarySignedSquareCurl432(A:Cochain N)(x:Site N)(s t:Step):
    actualLinearSignedSquare432 A x s t=
      ((actualOldOrdinaryStationaryStepSign432 s*actualOldOrdinaryStationaryStepSign432 t:ℤ):ℝ)*
      curl A (actualLinearSquareBase432 x s t) (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t):=by
  rcases s with j|j <;> rcases t with i|i
  · simp [actualOldOrdinaryStationaryStepSign432,actualLinearSignedSquare432,actualLinearSquareBase432,
      actualLinearSquareAxis432,stepVal,stepEnd,curl] <;> ring
  · simp [actualOldOrdinaryStationaryStepSign432,actualLinearSignedSquare432,actualLinearSquareBase432,
      actualLinearSquareAxis432,stepVal,stepEnd,curl,advance_retreat,advance_retreat_comm] <;> ring
  · simp [actualOldOrdinaryStationaryStepSign432,actualLinearSignedSquare432,actualLinearSquareBase432,
      actualLinearSquareAxis432,stepVal,stepEnd,curl,advance_retreat,advance_retreat_comm] <;> ring
  · have h1:advance (retreat (retreat x j) i) i=retreat x j:=advance_retreat _ _
    have h2:advance (retreat (retreat x j) i) j=retreat x i:=by rw [retreat_comm x j i,advance_retreat]
    simp [actualOldOrdinaryStationaryStepSign432,actualLinearSignedSquare432,actualLinearSquareBase432,
      actualLinearSquareAxis432,stepVal,stepEnd,curl,h1,h2,retreat_comm x j i,advance_retreat,
      show advance (retreat (retreat x i) j) i=retreat x j by rw [retreat_comm x i j,advance_retreat]] <;> ring

structure ActualOldOrdinaryStationaryFaceHit432 where
  stem:List Step
  i:Fin 4
  j:Fin 4
  sign:ℤ

def actualOldOrdinaryStationarySwapFace432(h:ActualOldOrdinaryStationarySwapHit432):ActualOldOrdinaryStationaryFaceHit432:=
  match h.s,h.t with
  | .inl i,.inl j=>⟨h.stem,i,j,1⟩
  | .inl i,.inr j=>⟨h.stem++[.inr j],i,j,-1⟩
  | .inr i,.inl j=>⟨h.stem++[.inr i],i,j,-1⟩
  | .inr i,.inr j=>⟨h.stem++[.inr i,.inr j],i,j,1⟩

def actualOldOrdinaryStationaryFaceHitValue432 (A:Cochain N)(x:Site N)(h:ActualOldOrdinaryStationaryFaceHit432):ℝ:=
  (h.sign:ℝ)*curl A (endSigned x h.stem) h.i h.j

theorem actualOldOrdinaryStationarySwapFaceValue432 (A:Cochain N)(x:Site N)(h:ActualOldOrdinaryStationarySwapHit432):
  actualOldOrdinaryStationaryFaceHitValue432 A x (actualOldOrdinaryStationarySwapFace432 h)=actualOldOrdinaryStationarySwapHitValue432 A x h:=by
  rcases h with ⟨p,s,t⟩
  unfold actualOldOrdinaryStationarySwapHitValue432
  rw [actualOldOrdinaryStationarySignedSquareCurl432]
  rcases s with i|i <;> rcases t with j|j <;>
    simp [actualOldOrdinaryStationarySwapFace432,actualOldOrdinaryStationaryFaceHitValue432,actualOldOrdinaryStationaryStepSign432,
      actualLinearSquareAxis432,actualLinearSquareBase432,endSigned_append,endSigned,stepEnd]

theorem actualOldOrdinaryStationarySwapFaceLength432(h:ActualOldOrdinaryStationarySwapHit432):
  (actualOldOrdinaryStationarySwapFace432 h).stem.length≤h.stem.length+2:=by
  rcases h with ⟨p,s,t⟩; rcases s with i|i <;> rcases t with j|j <;> simp [actualOldOrdinaryStationarySwapFace432]

theorem actualOldOrdinaryStationarySwapFaceSign432(h:ActualOldOrdinaryStationarySwapHit432):
  |(actualOldOrdinaryStationarySwapFace432 h).sign|≤1:=by
  rcases h with ⟨p,s,t⟩; rcases s with i|i <;> rcases t with j|j <;> norm_num [actualOldOrdinaryStationarySwapFace432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationarySignedSquareCurl432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationarySwapFaceValue432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationarySwapFaceLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationarySwapFaceSign432
