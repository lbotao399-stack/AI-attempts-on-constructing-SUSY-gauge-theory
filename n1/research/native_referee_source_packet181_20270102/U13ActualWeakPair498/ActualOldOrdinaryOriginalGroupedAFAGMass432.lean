import ActualOldOrdinaryOriginalGroupedAFAG432
/-! Full complete row/col of actual grouped AF/AG. Their original
identity paths cancel exactly; the other chiral subtype carries
exactly the same grouped wave mass, with no cardinal factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1300000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

theorem actualOldOrdinaryOriginalGroupedAFMass432(L:ℕ)
    (S F:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (h:ActualOldOrdinaryOriginalShape432 S F)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (a:ℝ)(z:ℂ)(b:ℝ≥0∞)
    (hA:let A:=actualOldOrdinaryOriginalGroupedEnd432 N (S.adj.scale (Complex.exp (z/2))) F.adj h.adj.equiv (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) U readF a
      (∀i c,A.positiveRowMass i c≤b)∧(∀j e,A.positiveColumnMass j e≤b))
    (i:ActualOldOrdinaryOriginalCompression432 N M)(j:ActualOldOrdinaryOriginalNativeSpin432 N)(c e:Fin 3):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N (actualOldOrdinaryOriginalColorAF432 S z) (actualOldOrdinaryOriginalColorAF432 F 0)
      (actualOldOrdinaryOriginalColorAFShape432 h z 0).equiv (actualOldOrdinaryOriginalContourFineSite432 N M L) U readF a
    G.positiveRowMass i c≤b ∧ G.positiveColumnMass j e≤b:=by
  let A:=actualOldOrdinaryOriginalGroupedEnd432 N (S.adj.scale (Complex.exp (z/2))) F.adj h.adj.equiv (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) U readF a
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N (actualOldOrdinaryOriginalColorAF432 S z) (actualOldOrdinaryOriginalColorAF432 F 0)
      (actualOldOrdinaryOriginalColorAFShape432 h z 0).equiv (actualOldOrdinaryOriginalContourFineSite432 N M L) U readF a
  have he i j c e:G.positiveEntryMass i j c e=match i with | .inl _=>0 | .inr g=>A.positiveEntryMass g.val j c e:=
    actualOldOrdinaryOriginalGroupedAFEntry432 L S F h U readF a z i j c e
  change G.positiveRowMass i c≤b ∧ G.positiveColumnMass j e≤b
  constructor
  · unfold ActualCountableColorPath.positiveRowMass
    cases i with
    | inl f=>simp only [he,tsum_zero];exact bot_le
    | inr g=>simp only [he];exact hA.1 g.val c
  · unfold ActualCountableColorPath.positiveColumnMass
    have hh:(∑'i:ActualOldOrdinaryOriginalCompression432 N M,∑'c:Fin 3,G.positiveEntryMass i j c e)=
      (∑'f:ActualOldOrdinaryOriginalFinePlus432 N,∑'c:Fin 3,G.positiveEntryMass (.inl f) j c e)+
      (∑'g:ActualOldOrdinaryOriginalCoarseMinus432 M,∑'c:Fin 3,G.positiveEntryMass (.inr g) j c e):=ENNReal.summable.tsum_sum ENNReal.summable
    rw [hh]
    simp only [he,tsum_zero,zero_add]
    exact (actualOldOrdinaryPositiveSubtypeTsum432 (fun g:ActualOldOrdinaryOriginalNativeSpin432 M=>2≤g.2.val)
      (fun k=>∑'c:Fin 3,A.positiveEntryMass k j c e)).trans (hA.2 j e)

theorem actualOldOrdinaryOriginalGroupedAGMass432(L:ℕ)
    (S F:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (h:ActualOldOrdinaryOriginalShape432 S F)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (a:ℝ)(z:ℂ)(b:ℝ≥0∞)
    (hA:let A:=actualOldOrdinaryOriginalGroupedEnd432 N (S.scale (Complex.exp (z/2))) F h.equiv Prod.fst U readF a
      (∀i c,A.positiveRowMass i c≤b)∧(∀j e,A.positiveColumnMass j e≤b))
    (i:ActualOldOrdinaryOriginalCompression432 N M)(j:ActualOldOrdinaryOriginalNativeSpin432 M)(c e:Fin 3):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N (actualOldOrdinaryOriginalColorAG432 S z) (actualOldOrdinaryOriginalColorAG432 F 0)
      (actualOldOrdinaryOriginalColorAGShape432 h z 0).equiv (actualOldOrdinaryOriginalContourFineSite432 N M L) U readF a
    G.positiveRowMass i c≤b ∧ G.positiveColumnMass j e≤b:=by
  let A:=actualOldOrdinaryOriginalGroupedEnd432 N (S.scale (Complex.exp (z/2))) F h.equiv Prod.fst U readF a
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N (actualOldOrdinaryOriginalColorAG432 S z) (actualOldOrdinaryOriginalColorAG432 F 0)
      (actualOldOrdinaryOriginalColorAGShape432 h z 0).equiv (actualOldOrdinaryOriginalContourFineSite432 N M L) U readF a
  have he i j c e:G.positiveEntryMass i j c e=match i with | .inl f=>A.positiveEntryMass f.val j c e | .inr _=>0:=
    actualOldOrdinaryOriginalGroupedAGEntry432 L S F h U readF a z i j c e
  change G.positiveRowMass i c≤b ∧ G.positiveColumnMass j e≤b
  constructor
  · unfold ActualCountableColorPath.positiveRowMass
    cases i with
    | inl f=>simp only [he];exact hA.1 f.val c
    | inr g=>simp only [he,tsum_zero];exact bot_le
  · unfold ActualCountableColorPath.positiveColumnMass
    have hh:(∑'i:ActualOldOrdinaryOriginalCompression432 N M,∑'c:Fin 3,G.positiveEntryMass i j c e)=
      (∑'f:ActualOldOrdinaryOriginalFinePlus432 N,∑'c:Fin 3,G.positiveEntryMass (.inl f) j c e)+
      (∑'g:ActualOldOrdinaryOriginalCoarseMinus432 M,∑'c:Fin 3,G.positiveEntryMass (.inr g) j c e):=ENNReal.summable.tsum_sum ENNReal.summable
    rw [hh]
    simp only [he,tsum_zero,add_zero]
    exact (actualOldOrdinaryPositiveSubtypeTsum432 (fun f:ActualOldOrdinaryOriginalNativeSpin432 N=>f.2.val<2)
      (fun k=>∑'c:Fin 3,A.positiveEntryMass k j c e)).trans (hA.2 j e)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedAFMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedAGMass432
