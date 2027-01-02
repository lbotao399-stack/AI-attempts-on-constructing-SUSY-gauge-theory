import ActualOldOrdinaryOriginalGroupedEnd432
/-! Every literal flat constituent of the old complete-color path
bank is scalar times the color identity. Actual original
one/zero/add/scale/adj/mul/pow/series occurrence constructors
preserve this property per ordered path, not merely after
summing intermediate colors. Grouped flat residual also preserves
it at identity Vcolumn. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000
variable {I J K Read:Type}

def actualOldOrdinaryOriginalFlatPathScalar432(A:ActualCountableColorPath I J Read):Prop:=
  ∀i j p,∃a:ℂ,A.coeff i j p=a•(1:ActualColorBlock)

theorem actualOldOrdinaryOriginalFlatPathZero432:
    actualOldOrdinaryOriginalFlatPathScalar432 (ActualCountableColorPath.zero:ActualCountableColorPath I J Read):=by
  intro i j p;exact Empty.elim p

theorem actualOldOrdinaryOriginalFlatPathOne432 [DecidableEq I]:
    actualOldOrdinaryOriginalFlatPathScalar432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read):=by
  intro i j p
  change ∃a:ℂ,(if i=j then 1 else 0:ActualColorBlock)=a•1
  by_cases h:i=j
  · exact ⟨1,by simp [h]⟩
  · exact ⟨0,by simp [h]⟩

theorem actualOldOrdinaryOriginalFlatPathAdd432(A B:ActualCountableColorPath I J Read)
    (hA:actualOldOrdinaryOriginalFlatPathScalar432 A)(hB:actualOldOrdinaryOriginalFlatPathScalar432 B):
    actualOldOrdinaryOriginalFlatPathScalar432 (A.add B):=by
  intro i j p;cases p with
  | inl p=>exact hA i j p
  | inr p=>exact hB i j p

theorem actualOldOrdinaryOriginalFlatPathScale432(c:ℂ)(A:ActualCountableColorPath I J Read)
    (hA:actualOldOrdinaryOriginalFlatPathScalar432 A):
    actualOldOrdinaryOriginalFlatPathScalar432 (A.scale c):=by
  intro i j p
  obtain ⟨a,ha⟩:=hA i j p
  exact ⟨c*a,by change c•A.coeff i j p=_;rw [ha,smul_smul]⟩

theorem actualOldOrdinaryOriginalFlatPathAdj432(A:ActualCountableColorPath I J Read)
    (hA:actualOldOrdinaryOriginalFlatPathScalar432 A):
    actualOldOrdinaryOriginalFlatPathScalar432 A.adj:=by
  intro i j p
  obtain ⟨a,ha⟩:=hA j i p
  exact ⟨star a,by change (A.coeff j i p)ᴴ=_;rw [ha,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]⟩

theorem actualOldOrdinaryOriginalFlatPathMul432(A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)
    (hA:actualOldOrdinaryOriginalFlatPathScalar432 A)(hB:actualOldOrdinaryOriginalFlatPathScalar432 B):
    actualOldOrdinaryOriginalFlatPathScalar432 (A.mul B):=by
  intro i k p
  obtain ⟨a,ha⟩:=hA i p.1 p.2.1
  obtain ⟨b,hb⟩:=hB p.1 k p.2.2
  refine ⟨a*b,?_⟩
  change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=_
  rw [ha,hb,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.one_mul]

theorem actualOldOrdinaryOriginalFlatPathPow432 [DecidableEq I](A:ActualCountableColorPath I I Read)
    (hA:actualOldOrdinaryOriginalFlatPathScalar432 A)(n:ℕ):
    actualOldOrdinaryOriginalFlatPathScalar432 (A.pow n):=by
  induction n with
  | zero=>exact actualOldOrdinaryOriginalFlatPathOne432
  | succ n ih=>exact actualOldOrdinaryOriginalFlatPathMul432 A _ hA ih

theorem actualOldOrdinaryOriginalFlatPathSeries432(c:ℕ→ℂ)(A:ℕ→ActualCountableColorPath I J Read)
    (hA:∀n,actualOldOrdinaryOriginalFlatPathScalar432 (A n)):
    actualOldOrdinaryOriginalFlatPathScalar432 (ActualCountableColorPath.series c A):=by
  intro i j p
  obtain ⟨a,ha⟩:=hA p.1 i j p.2
  exact ⟨c p.1*a,by change c p.1•(A p.1).coeff i j p.2=_;rw [ha,smul_smul]⟩

theorem actualOldOrdinaryOriginalFlatPathTransport432(N:ℕ)(x:Fin 4→ZMod N)(p:List XuGap.ActualNativeSignedRootedPredictor851.Step):
    actualOldOrdinaryOriginalPathTransport432 N (fun _=>1) x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>cases s <;> simp [actualOldOrdinaryOriginalPathTransport432,ih]

theorem actualOldOrdinaryOriginalFlatPathGrouped432(N:ℕ)(A B:ActualCountableColorPath I J Read)
    (shape:∀i j,A.Path i j ≃ B.Path i j)
    (site:I→Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(w:ℝ)
    (hA:actualOldOrdinaryOriginalFlatPathScalar432 A)(hB:actualOldOrdinaryOriginalFlatPathScalar432 B):
    actualOldOrdinaryOriginalFlatPathScalar432
      (actualOldOrdinaryOriginalGroupedEnd432 N A B shape site (fun _=>1) readF w):=by
  intro i j p
  obtain ⟨a,ha⟩:=hA i j p
  obtain ⟨b,hb⟩:=hB i j (shape i j p)
  refine ⟨a-b,?_⟩
  unfold actualOldOrdinaryOriginalGroupedEnd432
  dsimp only []
  rw [actualOldOrdinaryOriginalFlatPathTransport432,adjoint_one,Matrix.mul_one,ha,hb,sub_smul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatPathZero432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatPathOne432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatPathAdd432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatPathScale432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatPathAdj432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatPathMul432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatPathPow432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatPathSeries432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatPathGrouped432
