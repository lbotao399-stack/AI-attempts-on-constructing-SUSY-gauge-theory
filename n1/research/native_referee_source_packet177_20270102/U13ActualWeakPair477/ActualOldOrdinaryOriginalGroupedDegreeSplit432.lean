import ActualOldOrdinaryOriginalStructuralShape432
import ActualOldOrdinaryCountablePositiveLinear432
/-! Exact label-wise group of the original countable degree series.
Positive masses preserve each original ordered occurrence; zero
degree and positive tail are genuine disjoint parts, not truncated
signed sums. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators ENNReal Matrix
set_option maxHeartbeats 1200000
variable {I J K Read:Type}

def actualOldOrdinaryOriginalMulSeriesEquiv432
    (A:ActualCountableColorPath I J Read)(B:ℕ→ActualCountableColorPath J K Read)(c:ℕ→ℂ)(i:I)(k:K):
    (A.mul (ActualCountableColorPath.series c B)).Path i k ≃ (Σ n:ℕ,(A.mul ((B n).scale (c n))).Path i k) where
  toFun p:=⟨p.2.2.1,⟨p.1,(p.2.1,p.2.2.2)⟩⟩
  invFun p:=⟨p.2.1,(p.2.2.1,⟨p.1,p.2.2.2⟩)⟩
  left_inv p:=by rcases p with ⟨j,p,n,q⟩; rfl
  right_inv p:=by rcases p with ⟨n,j,p,q⟩; rfl

theorem actualOldOrdinaryOriginalGroupedMulSeriesMass432(N:ℕ)
    (A A':ActualCountableColorPath I J Read)(B B':ℕ→ActualCountableColorPath J K Read)
    (hA:ActualOldOrdinaryOriginalShape432 A A')(hB:∀n,ActualOldOrdinaryOriginalShape432 (B n) (B' n))
    (c:ℕ→ℂ)(b:ℂ)(site:I→Fin 4→ZMod N)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)
    (i:I)(k:K)(u v:Fin 3):
    let X:=(A.mul (ActualCountableColorPath.series c B)).scale b
    let Y:=(A'.mul (ActualCountableColorPath.series c B')).scale b
    let h:= (hA.mul (ActualOldOrdinaryOriginalShape432.series hB c c)).scale b b
    let Xn n:=(A.mul ((B n).scale (c n))).scale b
    let Yn n:=(A'.mul ((B' n).scale (c n))).scale b
    let hn n:=(hA.mul ((hB n).scale (c n) (c n))).scale b b
    (actualOldOrdinaryOriginalGroupedEnd432 N X Y h.equiv site U readF a).positiveEntryMass i k u v=
      ∑'n:ℕ,(actualOldOrdinaryOriginalGroupedEnd432 N (Xn n) (Yn n) (hn n).equiv site U readF a).positiveEntryMass i k u v:=by
  dsimp only []
  unfold ActualCountableColorPath.positiveEntryMass
  rw [←ENNReal.tsum_sigma]
  let f (p:Σ n:ℕ,(A.mul ((B n).scale (c n))).Path i k):ℝ≥0∞:=
    (actualOldOrdinaryOriginalGroupedEnd432 N ((A.mul ((B p.1).scale (c p.1))).scale b)
      ((A'.mul ((B' p.1).scale (c p.1))).scale b)
      ((hA.mul ((hB p.1).scale (c p.1) (c p.1))).scale b b).equiv site U readF a).pricedEntry i k p.2 u v
  exact (actualOldOrdinaryOriginalMulSeriesEquiv432 A B c i k).tsum_eq f
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalMulSeriesEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedMulSeriesMass432
