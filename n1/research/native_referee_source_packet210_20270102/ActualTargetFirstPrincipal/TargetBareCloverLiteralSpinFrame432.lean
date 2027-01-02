import ActualOldOrdinaryPaperSpinGraphBlocks432

/-! Exact original Paper.Step02 gamma and gammaFive declaration split
with the original old recovered literal occupied spin graph. Both
same four-component basis matrices are definitionally identical.
Do not coimport with the full Paper.Step02 graph. This does not by
itself prove the old-to-target physical Majorana λ phase. -/
namespace Paper
open Matrix Complex
noncomputable section
def gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0,0,0,-I; 0,0,-I,0; 0,I,0,0; I,0,0,0], !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0],
    !![0,0,-I,0; 0,0,0,I; I,0,0,0; 0,-I,0,0], !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]]
/-- The chirality matrix. -/
def gammaFive : Matrix (Fin 4) (Fin 4) ℂ := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
end
end Paper
namespace TargetBareClover
open Step17Source.Occupied.HardTwo

theorem actualPaperGammaReentry432 : actualOldOrdinaryPaperGamma432=Paper.gamma:=rfl

theorem actualPaperGammaFiveReentry432 : actualOldOrdinaryPaperGammaFive432=Paper.gammaFive:=rfl
end TargetBareClover
#print axioms TargetBareClover.actualPaperGammaReentry432
#print axioms TargetBareClover.actualPaperGammaFiveReentry432
