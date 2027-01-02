import ActualOldOrdinaryOriginalCompressionShapes432
import ActualOldOrdinaryOriginalAFAGMass432
import ActualOldOrdinaryOriginalGroupedWaveMass432
/-! Exact actual mixed compression row with the original wave and
zero-wave flat counterpart. Its identity branch groups to zero
and its nontrivial S/S† branch is the true grouped wave path.
Complete mass only restricts the original chiral subtype. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1300000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

theorem actualOldOrdinaryOriginalGroupedAFEntry432(L:ℕ)
    (S F:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (h:ActualOldOrdinaryOriginalShape432 S F)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (a:ℝ)(z:ℂ)(i:ActualOldOrdinaryOriginalCompression432 N M)(j:ActualOldOrdinaryOriginalNativeSpin432 N)(c e:Fin 3):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N (actualOldOrdinaryOriginalColorAF432 S z) (actualOldOrdinaryOriginalColorAF432 F 0)
      (actualOldOrdinaryOriginalColorAFShape432 h z 0).equiv (actualOldOrdinaryOriginalContourFineSite432 N M L) U readF a
    let A:=actualOldOrdinaryOriginalGroupedEnd432 N (S.adj.scale (Complex.exp (z/2))) F.adj h.adj.equiv
      (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) U readF a
    G.positiveEntryMass i j c e=match i with | .inl _=>0 | .inr g=>A.positiveEntryMass g.val j c e:=by
  cases i with
  | inl f=>
    have hz:canonicalRoute (0:Fin 4→ℤ)=[]:=by apply List.length_eq_zero_iff.mp;rw [canonicalRoute_length];simp
    dsimp only []
    unfold ActualCountableColorPath.positiveEntryMass
    trans ∑'p:Unit,(0:ℝ≥0∞)
    · apply tsum_congr
      intro p
      simp [ActualCountableColorPath.pricedEntry,actualOldOrdinaryOriginalGroupedEnd432,actualOldOrdinaryOriginalColorAF432,
        actualOldOrdinaryOriginalColorAFShape432,actualOldOrdinaryOriginalPathTransport432,hz,adjoint_one]
    · simp
  | inr g=>
    dsimp only []
    unfold ActualCountableColorPath.positiveEntryMass
    apply tsum_congr
    intro p
    change S.adj.Path g.val j at p
    simp [ActualCountableColorPath.pricedEntry,actualOldOrdinaryOriginalGroupedEnd432,actualOldOrdinaryOriginalColorAF432,
      actualOldOrdinaryOriginalColorAFShape432,actualOldOrdinaryOriginalContourFineSite432,ActualCountableColorPath.scale]

theorem actualOldOrdinaryOriginalGroupedAGEntry432(L:ℕ)
    (S F:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (h:ActualOldOrdinaryOriginalShape432 S F)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (a:ℝ)(z:ℂ)(i:ActualOldOrdinaryOriginalCompression432 N M)(j:ActualOldOrdinaryOriginalNativeSpin432 M)(c e:Fin 3):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N (actualOldOrdinaryOriginalColorAG432 S z) (actualOldOrdinaryOriginalColorAG432 F 0)
      (actualOldOrdinaryOriginalColorAGShape432 h z 0).equiv (actualOldOrdinaryOriginalContourFineSite432 N M L) U readF a
    let A:=actualOldOrdinaryOriginalGroupedEnd432 N (S.scale (Complex.exp (z/2))) F h.equiv Prod.fst U readF a
    G.positiveEntryMass i j c e=match i with | .inl f=>A.positiveEntryMass f.val j c e | .inr _=>0:=by
  cases i with
  | inl f=>
    dsimp only []
    unfold ActualCountableColorPath.positiveEntryMass
    apply tsum_congr
    intro p
    change S.Path f.val j at p
    simp [ActualCountableColorPath.pricedEntry,actualOldOrdinaryOriginalGroupedEnd432,actualOldOrdinaryOriginalColorAG432,
      actualOldOrdinaryOriginalColorAGShape432,actualOldOrdinaryOriginalContourFineSite432,ActualCountableColorPath.scale]
  | inr g=>
    have hz:canonicalRoute (0:Fin 4→ℤ)=[]:=by apply List.length_eq_zero_iff.mp;rw [canonicalRoute_length];simp
    dsimp only []
    unfold ActualCountableColorPath.positiveEntryMass
    trans ∑'p:Unit,(0:ℝ≥0∞)
    · apply tsum_congr
      intro p
      simp [ActualCountableColorPath.pricedEntry,actualOldOrdinaryOriginalGroupedEnd432,actualOldOrdinaryOriginalColorAG432,
        actualOldOrdinaryOriginalColorAGShape432,actualOldOrdinaryOriginalPathTransport432,hz,adjoint_one]
    · simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedAFEntry432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedAGEntry432
