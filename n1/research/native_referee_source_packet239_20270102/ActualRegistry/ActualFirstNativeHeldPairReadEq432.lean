import ActualFirstNativeHeldOpenOrderedRead432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedComponentIntegrated851 OriginalActualCompletePathMatrix948
 OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
 OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
open ActualFirstNativeHeldPathOps432
variable {Z f Read:Type}[Fintype f][DecidableEq f]
variable {A J Pc B P M Mc:ActualOldNativeHeldPathFamily432 Z f f}
variable {rA:ActualPathReadRegistry432 A.shape Read}{rJ:ActualPathReadRegistry432 J.shape Read}
variable {rPc:ActualPathReadRegistry432 Pc.shape Read}{rB:ActualPathReadRegistry432 B.shape Read}
variable {rP:ActualPathReadRegistry432 P.shape Read}{rM:ActualPathReadRegistry432 M.shape Read}{rMc:ActualPathReadRegistry432 Mc.shape Read}
variable {x y:Z}{agree:Read→Prop}
variable (hA:ActualFirstNativeHeldPathReadEq432 A rA x y agree)(hJ:ActualFirstNativeHeldPathReadEq432 J rJ x y agree)
variable (hPc:ActualFirstNativeHeldPathReadEq432 Pc rPc x y agree)
variable (hB:ActualFirstNativeHeldPathReadEq432 B rB x y agree)(hP:ActualFirstNativeHeldPathReadEq432 P rP x y agree)
variable (hM:ActualFirstNativeHeldPathReadEq432 M rM x y agree)(hMc:ActualFirstNativeHeldPathReadEq432 Mc rMc x y agree)
theorem actualFirstNativePathCoefCast432{I J:Type}{A B:PathMatrix I J}(e:A=B)(i:I)(j:J)(p:A.Path i j):
    A.coef i j p=B.coef i j (cast (congrArg (fun D=>D.Path i j) e) p):=by
  cases e
  rfl
include hA hJ hPc hB hP hM hMc in
theorem actualFirstNativeHeldPairReadEq432:
    ActualFirstNativeHeldPathReadEq432 (actualOldNativeFixedPairPath432 A J Pc B P M Mc)
      (ActualPathReadRegistry432.actualPairReads432 rA rJ rPc rB rP rM rMc) x y agree:=by
  let O:=actualFirstNativeHeldOrdered432 B P M Mc A J Pc
  let rO:=ActualPathReadRegistry432.ordered (ActualPathReadRegistry432.actualRemovalReads432 rB rP) rM rMc
        (ActualPathReadRegistry432.actualCreationReads432 rA rJ rPc)
  have hO:=actualFirstNativeHeldOrderedReadEq432 hA hJ hPc hB hP hM hMc
  change ActualFirstNativeHeldPathReadEq432 (actualOldNativeFixedPairPath432 A J Pc B P M Mc) (ActualPathReadRegistry432.continued actualSide rO) x y agree
  intro i j p hp
  let side:=actualSide (f:=f)
  let Mx:=O.at x
  let My:=O.at y
  let ex: (chooseSource side O.shape i j).Path i j=(chooseSource side Mx i j).Path i j:=
    actualOldNativeFixedPairPathShape432 A J Pc B P M Mc x i j
  let ey: (chooseSource side O.shape i j).Path i j=(chooseSource side My i j).Path i j:=
    actualOldNativeFixedPairPathShape432 A J Pc B P M Mc y i j
  change (chooseSource side Mx i j).coef i j (cast ex p)=
    (chooseSource side My i j).coef i j (cast ey p)
  by_cases h:side i=side j
  · have ha:ActualFirstNativeHeldPathReadEq432 (readAdd432 (readScale432 (1/2) O)
        (readScale432 (-1/2) (readTranspose432 O))) (ActualPathReadRegistry432.anti rO) x y agree:=
      (hO.scale (1/2)).add (hO.transpose.scale (-1/2))
    have h0:chooseSource side O.shape i j=antiPath O.shape:=if_pos h
    have hx:chooseSource side Mx i j=antiPath Mx:=if_pos h
    have hy:chooseSource side My i j=antiPath My:=if_pos h
    let q:=cast (congrArg (fun D=>D.Path i j) h0) p
    have hr:∀r∈rO.anti i j q,agree r:=by
      intro r hr
      apply hp r
      change r ∈ ActualPathReadRegistry432.continued side rO i j p
      unfold ActualPathReadRegistry432.continued
      simp only [dif_pos h,id_eq]
      exact hr
    have hcx:=actualFirstNativePathCoefCast432 hx i j (cast ex p)
    have hcy:=actualFirstNativePathCoefCast432 hy i j (cast ey p)
    rw [hcx,hcy]
    simp only [cast_cast]
    change (readAdd432 (readScale432 (1/2) O) (readScale432 (-1/2) (readTranspose432 O))).coeff x i j q = _
    exact ha i j q hr
  · have h0:chooseSource side O.shape i j=O.shape:=if_neg h
    have hx:chooseSource side Mx i j=Mx:=if_neg h
    have hy:chooseSource side My i j=My:=if_neg h
    let q:=cast (congrArg (fun D=>D.Path i j) h0) p
    have hr:∀r∈rO i j q,agree r:=by
      intro r hr
      apply hp r
      change r ∈ ActualPathReadRegistry432.continued side rO i j p
      unfold ActualPathReadRegistry432.continued
      simp only [dif_neg h,id_eq]
      exact hr
    have hcx:=actualFirstNativePathCoefCast432 hx i j (cast ex p)
    have hcy:=actualFirstNativePathCoefCast432 hy i j (cast ey p)
    rw [hcx,hcy]
    simp only [cast_cast]
    change O.coeff x i j q=_
    exact hO i j q hr
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeHeldPairReadEq432
