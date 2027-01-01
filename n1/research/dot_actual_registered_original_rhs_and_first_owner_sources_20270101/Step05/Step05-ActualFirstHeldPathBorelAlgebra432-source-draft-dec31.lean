import ActualChronologicalHeldPathSource432
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Each literal dependent path label survives the fixed selected
chart. Numerical coefficient Borel closure uses original PathMatrix
operations (no dense matrix equality or dynamic path reindex). -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
open MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z] {I J K:Type*}

def actualHeldPathBorel432 (A:ActualHeldPathFamily Z I J):Prop:=
  ∀i j p,Measurable (fun z=>A.coeff z i j p)

def actualHeldPathMul432 [Fintype J](A:ActualHeldPathFamily Z I J)
    (B:ActualHeldPathFamily Z J K):ActualHeldPathFamily Z I K where
  shape:=mulPath A.shape B.shape
  coeff z i j p:=A.coeff z i p.1 p.2.1* B.coeff z p.1 j p.2.2

theorem actualHeldPathMulAt432 [Fintype J](A:ActualHeldPathFamily Z I J)
    (B:ActualHeldPathFamily Z J K)(z:Z):
    (actualHeldPathMul432 A B).at z=mulPath (A.at z) (B.at z):=rfl

theorem actualHeldPathMulBorel432 [Fintype J](A:ActualHeldPathFamily Z I J)
    (B:ActualHeldPathFamily Z J K)(hA:actualHeldPathBorel432 A)(hB:actualHeldPathBorel432 B):
    actualHeldPathBorel432 (actualHeldPathMul432 A B):=by
  intro i j p
  exact (hA i p.1 p.2.1).mul (hB p.1 j p.2.2)

def actualHeldPathTranspose432 (A:ActualHeldPathFamily Z I J):ActualHeldPathFamily Z J I where
  shape:=transposePath A.shape
  coeff z j i p:=A.coeff z i j p

theorem actualHeldPathTransposeAt432 (A:ActualHeldPathFamily Z I J)(z:Z):
    (actualHeldPathTranspose432 A).at z=transposePath (A.at z):=rfl

theorem actualHeldPathTransposeBorel432 (A:ActualHeldPathFamily Z I J)
    (hA:actualHeldPathBorel432 A):actualHeldPathBorel432 (actualHeldPathTranspose432 A):=by
  intro j i p
  exact hA i j p

def actualHeldPathAdj432 (A:ActualHeldPathFamily Z I J):ActualHeldPathFamily Z J I where
  shape:=adjPath A.shape
  coeff z j i p:=star (A.coeff z i j p)

theorem actualHeldPathAdjAt432 (A:ActualHeldPathFamily Z I J)(z:Z):
    (actualHeldPathAdj432 A).at z=adjPath (A.at z):=rfl

theorem actualHeldPathAdjBorel432 (A:ActualHeldPathFamily Z I J)
    (hA:actualHeldPathBorel432 A):actualHeldPathBorel432 (actualHeldPathAdj432 A):=by
  intro j i p
  exact continuous_star.measurable.comp (hA i j p)

def actualHeldPathAdd432 (A B:ActualHeldPathFamily Z I J):ActualHeldPathFamily Z I J where
  shape:=addPath A.shape B.shape
  coeff z i j
    | .inl p=>A.coeff z i j p
    | .inr p=>B.coeff z i j p

theorem actualHeldPathAddAt432 (A B:ActualHeldPathFamily Z I J)(z:Z):
    (actualHeldPathAdd432 A B).at z=addPath (A.at z) (B.at z):=rfl

theorem actualHeldPathAddBorel432 (A B:ActualHeldPathFamily Z I J)
    (hA:actualHeldPathBorel432 A)(hB:actualHeldPathBorel432 B):
    actualHeldPathBorel432 (actualHeldPathAdd432 A B):=by
  intro i j p
  cases p with
  | inl p=>exact hA i j p
  | inr p=>exact hB i j p

def actualHeldPathCol432 (A:ActualHeldPathFamily Z I J)
    (B:ActualHeldPathFamily Z I K):ActualHeldPathFamily Z I (Sum J K) where
  shape:=colPath A.shape B.shape
  coeff z i j:=by
    cases j with
    | inl j=>exact A.coeff z i j
    | inr j=>exact B.coeff z i j

theorem actualHeldPathColAt432 (A:ActualHeldPathFamily Z I J)
    (B:ActualHeldPathFamily Z I K)(z:Z):
    (actualHeldPathCol432 A B).at z=colPath (A.at z) (B.at z):=rfl

theorem actualHeldPathColBorel432 (A:ActualHeldPathFamily Z I J)
    (B:ActualHeldPathFamily Z I K)(hA:actualHeldPathBorel432 A)(hB:actualHeldPathBorel432 B):
    actualHeldPathBorel432 (actualHeldPathCol432 A B):=by
  intro i j
  cases j with
  | inl j=>exact hA i j
  | inr j=>exact hB i j

def actualHeldPathRow432 (A:ActualHeldPathFamily Z I K)
    (B:ActualHeldPathFamily Z J K):ActualHeldPathFamily Z (Sum I J) K:=
  actualHeldPathTranspose432 (actualHeldPathCol432 (actualHeldPathTranspose432 A) (actualHeldPathTranspose432 B))

theorem actualHeldPathRowAt432 (A:ActualHeldPathFamily Z I K)
    (B:ActualHeldPathFamily Z J K)(z:Z):
    (actualHeldPathRow432 A B).at z=rowPath (A.at z) (B.at z):=rfl

theorem actualHeldPathRowBorel432 (A:ActualHeldPathFamily Z I K)
    (B:ActualHeldPathFamily Z J K)(hA:actualHeldPathBorel432 A)(hB:actualHeldPathBorel432 B):
    actualHeldPathBorel432 (actualHeldPathRow432 A B):=
  actualHeldPathTransposeBorel432 _ (actualHeldPathColBorel432 _ _
    (actualHeldPathTransposeBorel432 _ hA) (actualHeldPathTransposeBorel432 _ hB))

def actualHeldPathConst432 (A:PathMatrix I J):ActualHeldPathFamily Z I J:=
  ⟨A,fun _=>A.coef⟩

theorem actualHeldPathConstAt432 (A:PathMatrix I J)(z:Z):
    (actualHeldPathConst432 A).at z=A:=by cases A;rfl

theorem actualHeldPathConstBorel432 (A:PathMatrix I J):
    actualHeldPathBorel432 (Z:=Z) (actualHeldPathConst432 A):=by
  intro i j p
  exact measurable_const

end
end Step17Source.Occupied.Marked
