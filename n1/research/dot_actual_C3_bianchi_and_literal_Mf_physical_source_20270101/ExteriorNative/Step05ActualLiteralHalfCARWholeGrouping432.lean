import Step05ActualComparisonWholeGroupedModeSymbol432
import Step05ActualLiteralThreeListKeyEmbedding432
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
noncomputable section
namespace XuGap.ActualWickOrderedRecords851
def signedBasis (S:Type*)[DecidableEq S](i:S):S→₀ℂ:=Finsupp.single i 1

def signedContraction (S:Type*)(c:S→S→ℂ)(i:S):Module.Dual ℂ (S→₀ℂ):=
  Finsupp.linearCombination ℂ (c i)

theorem actualSignedContractionRead [DecidableEq S](c:S→S→ℂ)(i j:S):
    signedContraction S c i (signedBasis S j)=c i j:=by
  simp [signedContraction,signedBasis,Finsupp.linearCombination_single]

end XuGap.ActualWickOrderedRecords851
namespace Step17Source.Occupied.Marked
open CliffordAlgebra
open XuGap.ActualWickOrderedRecords851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
variable {F:Type*}[DecidableEq F]

def actualComparisonHalfCAR : SignedSlot F→SignedSlot F→ℂ
  | .inl i,.inr j=>if i=j then 1/2 else 0
  | .inr i,.inl j=>if i=j then 1/2 else 0
  | _,_=>0

theorem actualComparisonHalfCAR_symm (i j:SignedSlot F):
    actualComparisonHalfCAR i j=actualComparisonHalfCAR j i:=by
  cases i <;> cases j <;> simp [actualComparisonHalfCAR,eq_comm]

def actualComparisonBilin : LinearMap.BilinForm ℂ (SignedSlot F→₀ℂ):=
  Finsupp.linearCombination ℂ (signedContraction (SignedSlot F) actualComparisonHalfCAR)

def actualComparisonQuadratic : QuadraticForm ℂ (SignedSlot F→₀ℂ):=
  (actualComparisonBilin (F:=F)).toQuadraticMap

theorem actualComparisonBilin_basis (i:SignedSlot F):
    actualComparisonBilin (signedBasis _ i)=
      signedContraction _ actualComparisonHalfCAR i:=by
  simp [actualComparisonBilin,signedBasis,Finsupp.linearCombination_single]

theorem actualComparisonQuadratic_basis (i:SignedSlot F):
    actualComparisonQuadratic (signedBasis _ i)=0:=by
  rw [actualComparisonQuadratic,LinearMap.BilinMap.toQuadraticMap_apply,
    actualComparisonBilin_basis,actualSignedContractionRead]
  cases i <;> rfl

abbrev ActualComparisonClifford (F:Type*)[DecidableEq F]:=
  CliffordAlgebra (actualComparisonQuadratic (F:=F))
abbrev ActualComparisonExterior (F:Type*):=
  ExteriorAlgebra ℂ (SignedSlot F→₀ℂ)

def actualComparisonCARWord : List (SignedSlot F)→ActualComparisonClifford F
  | []=>1
  | i::w=>ι actualComparisonQuadratic (signedBasis _ i)*actualComparisonCARWord w

theorem actualComparisonCAR_nilsquare (i:SignedSlot F):
    ι actualComparisonQuadratic (signedBasis _ i)*
      ι actualComparisonQuadratic (signedBasis _ i)=0:=by
  rw [ι_sq_scalar,actualComparisonQuadratic_basis,map_zero]

/-- The full physical comparison algebra has {a_i,a_j†}=δ_{ij}.
No contact subtraction is applied to the raw/inherited lists here. -/
theorem actualComparisonCAR_pair (i j:SignedSlot F):
    ι actualComparisonQuadratic (signedBasis _ i)*ι actualComparisonQuadratic (signedBasis _ j)+
      ι actualComparisonQuadratic (signedBasis _ j)*ι actualComparisonQuadratic (signedBasis _ i)=
      algebraMap ℂ (ActualComparisonClifford F)
        (actualComparisonHalfCAR i j+actualComparisonHalfCAR j i):=by
  rw [ι_mul_ι_add_swap,QuadraticMap.polar]
  congr 1
  simp only [actualComparisonQuadratic,LinearMap.BilinMap.toQuadraticMap_apply,map_add,
    LinearMap.add_apply,actualComparisonBilin_basis,actualSignedContractionRead]
  ring

theorem actualComparisonChangeFormProof:
    (-(actualComparisonBilin (F:=F))).toQuadraticMap=
      (0:QuadraticForm ℂ (SignedSlot F→₀ℂ))-actualComparisonQuadratic:=by
  ext v
  simp [actualComparisonQuadratic,LinearMap.BilinMap.toQuadraticMap_apply]

/-- Exact whole physical comparison symbol: change form after
multiplication in the CAR algebra, not product of separate symbols. -/
def actualComparisonSymbolMap : ActualComparisonClifford F →ₗ[ℂ] ActualComparisonExterior F:=
  changeForm (actualComparisonChangeFormProof (F:=F))

def actualComparisonCanonicalSymbol (w:List (SignedSlot F)):ActualComparisonExterior F:=
  actualComparisonSymbolMap (actualComparisonCARWord w)


open XuGap.MagneticFock947 Step17Source.Occupied.HardTwo
variable {n:ℕ}

/-- Actual original true Bool-create convention, inl creation. -/
def actualComparisonSignedMode432 (e:Fin n≃F)(z:RawComparisonSlot944 n):SignedSlot F:=
  if z.2 then Sum.inl (e z.1) else Sum.inr (e z.1)

theorem actualComparisonHalfCARDistinctMode432 (e:Fin n≃F)
    (z w:RawComparisonSlot944 n)(h:z.1≠w.1):
    actualComparisonHalfCAR (actualComparisonSignedMode432 e z) (actualComparisonSignedMode432 e w)=0:=by
  have hh:e z.1≠e w.1:=fun h'=>h (e.injective h')
  rcases z with ⟨z,bz⟩
  rcases w with ⟨w,bw⟩
  cases bz <;> cases bw <;> simp [actualComparisonSignedMode432,actualComparisonHalfCAR,hh,Ne.symm hh]

theorem actualComparisonModeAnti432 (e:Fin n≃F)
    (z w:RawComparisonSlot944 n)(h:z.1≠w.1):
    CliffordAlgebra.ι (actualComparisonQuadratic (F:=F)) (signedBasis _ (actualComparisonSignedMode432 e z))*
      CliffordAlgebra.ι (actualComparisonQuadratic (F:=F)) (signedBasis _ (actualComparisonSignedMode432 e w))=
      -(CliffordAlgebra.ι (actualComparisonQuadratic (F:=F)) (signedBasis _ (actualComparisonSignedMode432 e w))*
      CliffordAlgebra.ι (actualComparisonQuadratic (F:=F)) (signedBasis _ (actualComparisonSignedMode432 e z))) :=by
  apply eq_neg_of_add_eq_zero_left
  rw [actualComparisonCAR_pair,actualComparisonHalfCARDistinctMode432 e z w h,
    actualComparisonHalfCARDistinctMode432 e w z (Ne.symm h),zero_add,map_zero]

theorem actualComparisonModeOrth432 (e:Fin n≃F)
    (z w:RawComparisonSlot944 n)(h:z.1≠w.1):
    (-actualComparisonBilin (F:=F)) (signedBasis _ (actualComparisonSignedMode432 e z))
      (signedBasis _ (actualComparisonSignedMode432 e w))=0:=by
  simp [actualComparisonBilin_basis,actualSignedContractionRead,
    actualComparisonHalfCARDistinctMode432 e z w h]

theorem actualComparisonModeWordLiteral432 (e:Fin n≃F)(l:List (RawComparisonSlot944 n)):
    actualComparisonModeWord432 actualComparisonQuadratic
      (signedBasis _∘actualComparisonSignedMode432 e) l =
      actualComparisonCARWord (l.map (actualComparisonSignedMode432 e)):=by
  induction l with
  | nil=>rfl
  | cons z l ih=>simp [actualComparisonModeWordCons432,actualComparisonCARWord,ih]

theorem actualComparisonLiteralWholeGroupedSymbol432 (e:Fin n≃F)
    (l:List (RawComparisonSlot944 n)) (is:List (Fin n))
    (hnd:is.Nodup) (his:∀ z∈l,z.1∈is):
    actualComparisonCanonicalSymbol (l.map (actualComparisonSignedMode432 e))=
      groupedRawSign l is •
        (is.map fun i=>actualComparisonCanonicalSymbol
          ((l.filter fun z=>z.1==i).map (actualComparisonSignedMode432 e))).prod :=by
  have h := actualComparisonWholeGroupedModeSymbol432
    (actualComparisonQuadratic (F:=F)) (-actualComparisonBilin (F:=F))
    actualComparisonChangeFormProof
    (signedBasis _∘actualComparisonSignedMode432 e)
    (actualComparisonModeAnti432 e) (actualComparisonModeOrth432 e) l is hnd his
  simp only [actualComparisonModeWordLiteral432] at h
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualComparisonLiteralWholeGroupedSymbol432
