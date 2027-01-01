import Step05ActualOriginalComparisonModeClifford432
noncomputable section
namespace Step17Source.Occupied.Marked
open CliffordAlgebra OriginalActualThreeListArgumentMatrices948 XuGap.ActualWickOrderedRecords851 XuGap.MagneticFock947 Step17Source.Occupied.HardTwo
variable {n:ℕ} {F:Type*}[DecidableEq F]
structure ComparisonBranch (n : ℕ) where
  coeff : ℂ
  signedSlots : List (RawComparisonSlot944 n)

def modeBranches (i : Fin n) : RawComparisonNormal944 → List (ComparisonBranch n)
  | .zero => []
  | .unit => [⟨1,[]⟩]
  | .creation => [⟨1,[(i,true)]⟩]
  | .erasure => [⟨1,[(i,false)]⟩]
  | .createErase => [⟨1,[(i,true),(i,false)]⟩,⟨1/2,[]⟩]
  | .eraseCreate => [⟨-1,[(i,true),(i,false)]⟩,⟨1/2,[]⟩]


def actualComparisonExteriorModeWord432 (e:Fin n≃F)(l:List (RawComparisonSlot944 n)) :
    ActualComparisonExterior F :=
  actualExteriorVectorWord432 (l.map (signedBasis _∘actualComparisonSignedMode432 e))

def actualComparisonModeBranchValue432 (e:Fin n≃F)(b:ComparisonBranch n) :
    ActualComparisonExterior F :=
  b.coeff • actualComparisonExteriorModeWord432 e b.signedSlots

theorem actualComparisonExteriorPairAnticommuting432 (f:F):
    ExteriorAlgebra.ι ℂ (signedBasis (SignedSlot F) (.inr f))*
      ExteriorAlgebra.ι ℂ (signedBasis (SignedSlot F) (.inl f))=
      -(ExteriorAlgebra.ι ℂ (signedBasis (SignedSlot F) (.inl f))*
      ExteriorAlgebra.ι ℂ (signedBasis (SignedSlot F) (.inr f))) :=by
  apply eq_neg_of_add_eq_zero_left
  change CliffordAlgebra.ι (0:QuadraticForm ℂ (SignedSlot F→₀ℂ)) (signedBasis _ (.inr f))*
    CliffordAlgebra.ι 0 (signedBasis _ (.inl f))+
    CliffordAlgebra.ι 0 (signedBasis _ (.inl f))*CliffordAlgebra.ι 0 (signedBasis _ (.inr f))=0
  rw [ι_mul_ι_add_swap]
  simp [QuadraticMap.polar]

theorem actualComparisonModePairSymbol432 (f:F)(b:Bool):
    actualComparisonSymbolMap (F:=F)
      (actualOriginalComparisonModeEval432 f (if b then .createErase else .eraseCreate)) =
    (if b then (1:ℂ) else -1) •
      (ExteriorAlgebra.ι ℂ (signedBasis (SignedSlot F) (.inl f))*
        ExteriorAlgebra.ι ℂ (signedBasis (SignedSlot F) (.inr f)))+
      (1/2:ℂ) • (1:ActualComparisonExterior F) :=by
  cases b <;>
    simp [actualOriginalComparisonModeEval432,actualComparisonSymbolMap,changeForm_ι_mul,
      changeForm_ι,contractLeft_ι,actualComparisonBilin_basis,actualSignedContractionRead,
      actualComparisonHalfCAR,actualComparisonExteriorPairAnticommuting432,Algebra.algebraMap_eq_smul_one]
  
theorem actualComparisonOriginalModeBranchesSymbol432 (e:Fin n≃F)(i:Fin n)(s:RawComparisonNormal944):
    ((modeBranches i s).map (actualComparisonModeBranchValue432 e)).sum =
      actualComparisonSymbolMap (actualOriginalComparisonModeEval432 (e i) s) :=by
  cases s <;>
    simp [modeBranches,actualComparisonModeBranchValue432,actualComparisonExteriorModeWord432,
      actualComparisonSignedMode432,actualExteriorVectorWord432,actualOriginalComparisonModeEval432,
      actualComparisonSymbolMap,changeForm_ι]
  · simpa [actualOriginalComparisonModeEval432,actualComparisonSymbolMap] using
      (actualComparisonModePairSymbol432 (e i) true).symm
  · simpa [actualOriginalComparisonModeEval432,actualComparisonSymbolMap] using
      (actualComparisonModePairSymbol432 (e i) false).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualComparisonModePairSymbol432
#print axioms Step17Source.Occupied.Marked.actualComparisonOriginalModeBranchesSymbol432
