import OriginalActualThreeListArgumentMatrices948
import OriginalActualWickOrderedRecords851
import Mathlib.Tactic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Original Rotation §4: the entire ordered comparison Clifford word
(not each Q_j separately) becomes its exact antisymmetric symbol by
subtracting half the CAR. Opposite signed slots at one coordinate
have symmetric contraction 1/2, other pairs zero. Original occurrence
support/priority retained by the separate true chosen graph, even
when this symbol deletes a pair. Source only. -/
noncomputable section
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

theorem actualComparisonCanonicalSymbol_exact (w:List (SignedSlot F)):
    actualComparisonCanonicalSymbol w=
      actualWickState (signedBasis (SignedSlot F))
        (signedContraction (SignedSlot F) actualComparisonHalfCAR) w:=by
  induction w with
  | nil=>simp [actualComparisonCanonicalSymbol,actualComparisonSymbolMap,
      actualComparisonCARWord,actualWickState]
  | cons i w ih=>
    unfold actualComparisonCanonicalSymbol at *
    rw [actualComparisonCARWord]
    change changeForm actualComparisonChangeFormProof
      (ι actualComparisonQuadratic (signedBasis _ i)*actualComparisonCARWord w)=_
    rw [changeForm_ι_mul]
    change ι (0:QuadraticForm ℂ (SignedSlot F→₀ℂ)) (signedBasis _ i)*actualComparisonSymbolMap
        (actualComparisonCARWord w)-
      contractLeft (Q:=(0:QuadraticForm ℂ (SignedSlot F→₀ℂ)))
        ((-actualComparisonBilin) (signedBasis _ i)) (actualComparisonSymbolMap (actualComparisonCARWord w))=_
    rw [ih]
    simp [actualWickState,actualComparisonBilin_basis,map_neg,LinearMap.neg_apply,sub_neg_eq_add]

/-- One actual ordered comparison region term (coefficient includes
the original local comparison/dressing scalar), then the exact
physical Q_k⋯Q_1 chosen order exteriorized ONCE. -/
abbrev PhysicalComparisonTerm (F:Type*):=ℂ×List (SignedSlot F)

def actualComparisonRegionPolynomial (terms:List (PhysicalComparisonTerm F)):
    ActualComparisonClifford F:=
  (terms.map fun t=>t.1 • actualComparisonCARWord t.2).sum

def actualWholeComparisonCAR (regions:List (List (PhysicalComparisonTerm F))):
    ActualComparisonClifford F:=
  (regions.map actualComparisonRegionPolynomial).prod

def actualWholeComparisonSymbol (regions:List (List (PhysicalComparisonTerm F))):
    ActualComparisonExterior F:=
  actualComparisonSymbolMap (actualWholeComparisonCAR regions)

theorem actualWholeComparisonSymbol_one (t:PhysicalComparisonTerm F):
    actualWholeComparisonSymbol [[t]]=t.1 • actualComparisonCanonicalSymbol t.2:=by
  simp [actualWholeComparisonSymbol,actualWholeComparisonCAR,actualComparisonRegionPolynomial,
    actualComparisonCanonicalSymbol]

/-- Actual repeated-coordinate word automaton. Right multiplication
by one canonical letter; no pairings enumerated inside this exact
one-coordinate reduction. -/
inductive ActualLocalCARState
  | zero | unit | create | remove | createRemove | removeCreate
  deriving DecidableEq

def actualLocalCARAppend : ActualLocalCARState→Bool→ActualLocalCARState
  | .zero,_=>.zero
  | .unit,false=>.create
  | .unit,true=>.remove
  | .create,false=>.zero
  | .create,true=>.createRemove
  | .remove,false=>.removeCreate
  | .remove,true=>.zero
  | .createRemove,false=>.create
  | .createRemove,true=>.zero
  | .removeCreate,false=>.zero
  | .removeCreate,true=>.remove

def actualLocalCARSlot (f:F)(remove:Bool):SignedSlot F:=
  if remove then .inr f else .inl f

def actualLocalCAREval (f:F):ActualLocalCARState→ActualComparisonClifford F
  | .zero=>0
  | .unit=>1
  | .create=>ι actualComparisonQuadratic (signedBasis _ (.inl f))
  | .remove=>ι actualComparisonQuadratic (signedBasis _ (.inr f))
  | .createRemove=>ι actualComparisonQuadratic (signedBasis _ (.inl f))*
      ι actualComparisonQuadratic (signedBasis _ (.inr f))
  | .removeCreate=>ι actualComparisonQuadratic (signedBasis _ (.inr f))*
      ι actualComparisonQuadratic (signedBasis _ (.inl f))

theorem actualLocalCARAppend_exact (f:F)(s:ActualLocalCARState)(b:Bool):
    actualLocalCAREval f (actualLocalCARAppend s b)=
      actualLocalCAREval f s*ι actualComparisonQuadratic (signedBasis _ (actualLocalCARSlot f b)):=by
  let C:=ι (actualComparisonQuadratic (F:=F)) (signedBasis _ (.inl f))
  let A:=ι (actualComparisonQuadratic (F:=F)) (signedBasis _ (.inr f))
  have hC:C*C=0:=actualComparisonCAR_nilsquare (.inl f)
  have hA:A*A=0:=actualComparisonCAR_nilsquare (.inr f)
  have hCA:C*A+A*C=1:=by
    dsimp [C,A]
    rw [actualComparisonCAR_pair]
    norm_num [actualComparisonHalfCAR]
  have hCAC:(C*A)*C=C:=by
    calc
      _=C*(A*C):=by rw [mul_assoc]
      _=C*(1-C*A):=by rw [show A*C=1-C*A from eq_sub_of_add_eq' hCA]
      _=C:=by rw [mul_sub,mul_one,←mul_assoc,hC,zero_mul,sub_zero]
  have hACA:(A*C)*A=A:=by
    calc
      _=A*(C*A):=by rw [mul_assoc]
      _=A*(1-A*C):=by rw [show C*A=1-A*C from eq_sub_of_add_eq hCA]
      _=A:=by rw [mul_sub,mul_one,←mul_assoc,hA,zero_mul,sub_zero]
  have hCAA:(C*A)*A=0:=by rw [mul_assoc,hA,mul_zero]
  have hACC:(A*C)*C=0:=by rw [mul_assoc,hC,mul_zero]
  cases s <;> cases b <;>
    simp [actualLocalCARAppend,actualLocalCAREval,actualLocalCARSlot,
      ←show C=ι actualComparisonQuadratic (signedBasis _ (.inl f)) from rfl,
      ←show A=ι actualComparisonQuadratic (signedBasis _ (.inr f)) from rfl,hC,hA,hCAA,hACC,hCAC,hACA]

def actualLocalCARReduce (word:List Bool):ActualLocalCARState:=
  word.foldl actualLocalCARAppend .unit

theorem actualLocalCARReduce_general (f:F)(s:ActualLocalCARState)(word:List Bool):
    actualLocalCAREval f (word.foldl actualLocalCARAppend s)=
      actualLocalCAREval f s*actualComparisonCARWord (word.map (actualLocalCARSlot f)):=by
  induction word generalizing s with
  | nil=>simp [actualComparisonCARWord]
  | cons b w ih=>
    simp only [List.foldl_cons,List.map_cons,actualComparisonCARWord]
    rw [ih,actualLocalCARAppend_exact,mul_assoc]

theorem actualLocalCARReduce_exact (f:F)(word:List Bool):
    actualLocalCAREval f (actualLocalCARReduce word)=
      actualComparisonCARWord (word.map (actualLocalCARSlot f)):=by
  simpa [actualLocalCARReduce,actualLocalCAREval] using
    actualLocalCARReduce_general f .unit word

end Step17Source.Occupied.Marked
