import Step05ActualThreeListConcreteSourceExpansion432
import Mathlib.Data.Matrix.Basic
noncomputable section
open scoped BigOperators Matrix
namespace OriginalActualCompletePathMatrix948
structure PathMatrix (m n : Type) where
  Path : m → n → Type
  finite : ∀ i j, Fintype (Path i j)
  coef : ∀ i j, Path i j → ℂ
  weight : ∀ i j, Path i j → ℝ
  weight_nonneg : ∀ i j t, 0 ≤ weight i j t

variable {l m n : Type}

noncomputable def signed (A : PathMatrix m n) : Matrix m n ℂ := fun i j => by
  letI := A.finite i j
  exact ∑ t, A.coef i j t

noncomputable def transposePath (A : PathMatrix m n) : PathMatrix n m where
  Path j i := A.Path i j
  finite j i := A.finite i j
  coef j i := A.coef i j
  weight j i := A.weight i j
  weight_nonneg j i := A.weight_nonneg i j

theorem signed_transposePath (A : PathMatrix m n) :
    signed (transposePath A) = (signed A)ᵀ := rfl
noncomputable def addPath (A B : PathMatrix m n) : PathMatrix m n where
  Path i j := Sum (A.Path i j) (B.Path i j)
  finite i j := by
    letI := A.finite i j
    letI := B.finite i j
    infer_instance
  coef i j := Sum.elim (A.coef i j) (B.coef i j)
  weight i j := Sum.elim (A.weight i j) (B.weight i j)
  weight_nonneg i j t := by
    cases t with
    | inl t => exact A.weight_nonneg i j t
    | inr t => exact B.weight_nonneg i j t

noncomputable def scalePath (z : ℂ) (A : PathMatrix m n) : PathMatrix m n where
  Path := A.Path
  finite := A.finite
  coef i j t := z*A.coef i j t
  weight := A.weight
  weight_nonneg := A.weight_nonneg

theorem signed_addPath (A B : PathMatrix m n) :
    signed (addPath A B) = signed A+signed B := by
  ext i j
  letI := A.finite i j
  letI := B.finite i j
  simp only [signed, addPath, Matrix.add_apply]
  change (∑ x : Sum (A.Path i j) (B.Path i j), Sum.elim (A.coef i j) (B.coef i j) x) = _
  simp [Fintype.sum_sum_type]

theorem signed_scalePath (z : ℂ) (A : PathMatrix m n) :
    signed (scalePath z A) = z • signed A := by
  ext i j
  letI := A.finite i j
  simp [signed, scalePath, Finset.mul_sum]
  rfl

noncomputable def antiPath (A : PathMatrix m m) : PathMatrix m m :=
  addPath (scalePath (1/2) A) (scalePath (-1/2) (transposePath A))
end OriginalActualCompletePathMatrix948
namespace OriginalOffcapInheritedThreeListPair948
variable {ι:Type*}(side:ι→ActualList)
theorem continuedPair_same (c : ι → ι → ℂ) (i j : ι)
    (h : side i = side j) :
    continuedPair side c i j = (c i j - c j i) / 2 := by
  simp [continuedPair, h]

theorem continuedPair_mixed (c : ι → ι → ℂ) (i j : ι)
    (h : side i ≠ side j) : continuedPair side c i j = c i j := by
  simp [continuedPair, h]

end OriginalOffcapInheritedThreeListPair948
namespace OriginalActualCompletePathMatrix948
open OriginalOffcapInheritedThreeListPair948
variable {n:Type}
noncomputable def chooseSource (side : n → ActualList) (A : PathMatrix n n) (i j : n) :
    PathMatrix n n := if side i = side j then antiPath A else A

noncomputable def continuedPath (side : n → ActualList) (A : PathMatrix n n) :
    PathMatrix n n where
  Path i j := (chooseSource side A i j).Path i j
  finite i j := (chooseSource side A i j).finite i j
  coef i j := (chooseSource side A i j).coef i j
  weight i j := (chooseSource side A i j).weight i j
  weight_nonneg i j := (chooseSource side A i j).weight_nonneg i j

theorem continuedPath_signed (side : n → ActualList) (A : PathMatrix n n) (i j : n) :
    signed (continuedPath side A) i j = continuedPair side (signed A) i j := by
  change signed (chooseSource side A i j) i j = _
  by_cases h : side i = side j
  · rw [continuedPair_same side _ _ _ h]
    simp only [chooseSource, if_pos h, antiPath, signed_addPath, signed_scalePath,
      signed_transposePath, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply]
    ring
  · rw [continuedPair_mixed side _ _ _ h]
    simp [chooseSource, h]

end OriginalActualCompletePathMatrix948
namespace XuGap.ActualRecordPathAssignments851
open XuGap.ActualWickOrderedRecords851
variable {n:ℕ}{Out:Type}[DecidableEq Out]
variable {O:Fin n→Type}[∀ i,Fintype (O i)] {P:(i:Fin n)→Fin n→Type}[∀ i j,Fintype (P i j)]
local notation "V"=> (Out→₀ℂ)
def trueOpenKernel (a:∀i,O i→ℂ)(target:∀i,O i→Out)(i:Fin n):V:=
  ∑p:O i,a i p • signedBasis Out (target i p)
def truePairKernel (c:∀i j,P i j→ℂ)(h:ℝ)(i j:Fin n):ℂ:=
  ∑p:P i j,c i j p/(h:ℂ)^2

end XuGap.ActualRecordPathAssignments851
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualExteriorCoefficientRead851 ActualRecordPathAssignments851
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
def originalActualBaseRead (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)(out:Finset Out):ℂ:=
  actualOutputCoefficient out
    (actualOpenTransfer (trueOpenKernel a target)
      (actualWickState (signedBasis (Fin n)) (signedContraction (Fin n) (truePairKernel c h)) (List.finRange n)))

end XuGap.ActualWickGeneratedBase851
namespace XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948 ActualWickGeneratedBase851
variable {K Out:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)
abbrev OpenOccurrence (i:Fin n):Type:=Σ out:Out,O.Path (key i) out
local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI : ∀ out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C.Path (key i) j):=C.finite (key i) j

def openCoefficient (i:Fin n)(p:OpenOccurrence key O i):ℂ:=O.coef (key i) p.1 p.2

def pairCoefficient (i:Fin n)(j:K)(p:C.Path (key i) j):ℂ:=C.coef (key i) j p

def actualPathWickRead (h:ℝ)(out:Finset Out):ℂ:=
  originalActualBaseRead (openCoefficient key O) (fun i j=>pairCoefficient key C i (key j))
    (fun _ p=>p.1) h out

end XuGap.ActualPathMatrixWickRead851
#print axioms OriginalActualCompletePathMatrix948.continuedPath_signed
#print axioms XuGap.ActualPathMatrixWickRead851.actualPathWickRead
