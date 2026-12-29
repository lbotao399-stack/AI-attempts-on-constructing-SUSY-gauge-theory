import XuGap.ActualStationaryRawHistoryAdmitted944

/-! The exact original paired raw step constructor supplies the
same complete fixed-source read comparison on every input in the
related physical chart. Across the real variable roster, each
stage carries its own admissible physical observer class. -/
namespace XuGap.ActualStationaryRawPairedHistory944
open XuGap.ActualStationaryRawHistoryRead944
open XuGap.ActualStationaryRawHistoryAdmitted944

structure StepPair (S T U V:Type*) (Rin:S→T→Prop) (Rout:U→V→Prop) where
  left:(U→ℂ)→S→ℂ
  right:(V→ℂ)→T→ℂ
  leftAdm:(U→ℂ)→Prop
  rightAdm:(V→ℂ)→Prop
  related:∀ f g,leftAdm f→ rightAdm g→ (∀ u v,Rout u v→f u=g v)→
    ∀ x y,Rin x y→left f x=right g y

theorem actualPairedHistory (S T:ℕ→Type*) (R:∀ j,S j→T j→Prop)
    (D:∀ j,StepPair (S (j+1)) (T (j+1)) (S j) (T j) (R (j+1)) (R j))
    (F:S 0→ℂ) (G:T 0→ℂ)
    (hF:(D 0).leftAdm F) (hG:(D 0).rightAdm G)
    (hL:∀ j f,(D j).leftAdm f→(D (j+1)).leftAdm ((D j).left f))
    (hR:∀ j f,(D j).rightAdm f→(D (j+1)).rightAdm ((D j).right f))
    (h0:∀ x y,R 0 x y→ F x=G y)
    (N:ℕ) (x:S N) (y:T N) (hxy:R N x y):
    rawHistory S (fun j=>(D j).left) F N x=
      rawHistory T (fun j=>(D j).right) G N y:=
  relatedRawHistory_admitted S T (fun j=>(D j).left) (fun j=>(D j).right)
    (fun j=>(D j).leftAdm) (fun j=>(D j).rightAdm) R F G hF hG hL hR h0
    (fun j=> (D j).related) N x y hxy

end XuGap.ActualStationaryRawPairedHistory944
#print axioms XuGap.ActualStationaryRawPairedHistory944.actualPairedHistory
