import ActualFirstNativeHeldPathReadAlgebra432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedComponentIntegrated851 OriginalActualCompletePathMatrix948
  OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
open ActualFirstNativeHeldPathOps432
variable {Z f c Read:Type}[Fintype f][DecidableEq f][Fintype c]
variable {A J Pc B P M Mc:ActualOldNativeHeldPathFamily432 Z f f}
variable {Ep:ActualOldNativeHeldPathFamily432 Z c f}{Eh:ActualOldNativeHeldPathFamily432 Z f c}
variable {rA:ActualPathReadRegistry432 A.shape Read}{rJ:ActualPathReadRegistry432 J.shape Read}
variable {rPc:ActualPathReadRegistry432 Pc.shape Read}{rB:ActualPathReadRegistry432 B.shape Read}
variable {rP:ActualPathReadRegistry432 P.shape Read}{rM:ActualPathReadRegistry432 M.shape Read}{rMc:ActualPathReadRegistry432 Mc.shape Read}
variable {rEp:ActualPathReadRegistry432 Ep.shape Read}{rEh:ActualPathReadRegistry432 Eh.shape Read}
variable {x y:Z}{agree:Read→Prop}
variable (hA:ActualFirstNativeHeldPathReadEq432 A rA x y agree)(hJ:ActualFirstNativeHeldPathReadEq432 J rJ x y agree)
variable (hPc:ActualFirstNativeHeldPathReadEq432 Pc rPc x y agree)
variable (hB:ActualFirstNativeHeldPathReadEq432 B rB x y agree)(hP:ActualFirstNativeHeldPathReadEq432 P rP x y agree)
variable (hEp:ActualFirstNativeHeldPathReadEq432 Ep rEp x y agree)(hEh:ActualFirstNativeHeldPathReadEq432 Eh rEh x y agree)
variable (hM:ActualFirstNativeHeldPathReadEq432 M rM x y agree)(hMc:ActualFirstNativeHeldPathReadEq432 Mc rMc x y agree)
def actualFirstNativeHeldCreation432(A J Pc:ActualOldNativeHeldPathFamily432 Z f f):ActualOldNativeHeldPathFamily432 Z f (ActualSlots f):=
  readCol432 (readTranspose432 (readMul432 A J))
    (readCol432 (readCol432 Pc readZero432) (readCol432 readOne432 readZero432))
def actualFirstNativeHeldRemoval432(B P:ActualOldNativeHeldPathFamily432 Z f f):ActualOldNativeHeldPathFamily432 Z (ActualSlots f) f:=
  readRow432 B (readRow432 (readRow432 readZero432 (readAdj432 P)) (readRow432 readZero432 readOne432))
include hA hJ hPc in
theorem actualFirstNativeHeldCreationReadEq432:
    ActualFirstNativeHeldPathReadEq432 (actualFirstNativeHeldCreation432 A J Pc)
      (ActualPathReadRegistry432.actualCreationReads432 rA rJ rPc) x y agree:=
  (hA.mul hJ).transpose.col ((hPc.col .zero).col (ActualFirstNativeHeldPathReadEq432.col .one .zero))
include hB hP in
theorem actualFirstNativeHeldRemovalReadEq432:
    ActualFirstNativeHeldPathReadEq432 (actualFirstNativeHeldRemoval432 B P)
      (ActualPathReadRegistry432.actualRemovalReads432 rB rP) x y agree:=
  hB.row ((ActualFirstNativeHeldPathReadEq432.row .zero hP.adj).row (ActualFirstNativeHeldPathReadEq432.row .zero .one))
include hA hJ hPc hB hP hEp hEh in
theorem actualFirstNativeHeldOpenReadEq432:
    ActualFirstNativeHeldPathReadEq432 (actualOldNativeFixedOpenPath432 A J Pc B P Ep Eh)
      (ActualPathReadRegistry432.actualOpenReads432 rA rJ rPc rB rP rEp rEh) x y agree:=
  (hEp.mul (actualFirstNativeHeldCreationReadEq432 hA hJ hPc)).transpose.col
    ((actualFirstNativeHeldRemovalReadEq432 hB hP).mul hEh)
def actualFirstNativeHeldOrdered432(B P M Mc A J Pc:ActualOldNativeHeldPathFamily432 Z f f):ActualOldNativeHeldPathFamily432 Z (ActualSlots f) (ActualSlots f):=
  readAdd432 (readTranspose432 (readMul432 (readMul432 (actualFirstNativeHeldRemoval432 B P) M) (actualFirstNativeHeldCreation432 A J Pc)))
    (readMul432 (readMul432 (actualFirstNativeHeldRemoval432 B P) Mc) (actualFirstNativeHeldCreation432 A J Pc))
include hA hJ hPc hB hP hM hMc in
theorem actualFirstNativeHeldOrderedReadEq432:
    ActualFirstNativeHeldPathReadEq432 (actualFirstNativeHeldOrdered432 B P M Mc A J Pc)
      (ActualPathReadRegistry432.ordered (ActualPathReadRegistry432.actualRemovalReads432 rB rP) rM rMc
        (ActualPathReadRegistry432.actualCreationReads432 rA rJ rPc)) x y agree:=
  (((actualFirstNativeHeldRemovalReadEq432 hB hP).mul hM).mul (actualFirstNativeHeldCreationReadEq432 hA hJ hPc)).transpose.add
    (((actualFirstNativeHeldRemovalReadEq432 hB hP).mul hMc).mul (actualFirstNativeHeldCreationReadEq432 hA hJ hPc))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeHeldOpenReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeHeldOrderedReadEq432
