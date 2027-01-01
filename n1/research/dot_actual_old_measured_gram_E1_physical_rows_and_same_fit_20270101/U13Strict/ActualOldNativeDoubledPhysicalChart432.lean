import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldOrdinaryUncutFlatPhysicalRowsCoreUnified432

/-! The literal native physical doubled chart FC/CC, not a new
external face enumeration. Exact finite equivalence of the true
(sum type exterior form, doubled component, color) row indexing. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators

def actualOldNativeDoubledPhysicalChart432(n:ℕ):
    FC (RegisteredFace n)≃Site n × HistDoubledTwo × Fin 3 where
  toFun p:=(p.1.1,registeredDoubledFace p.1.2 p.2.1,p.2.2)
  invFun q:=match q.2.1 with
    | .inl I=>((q.1,I),0,q.2.2)
    | .inr I=>((q.1,I),1,q.2.2)
  left_inv p:=by
    obtain ⟨⟨x,I⟩,j,c⟩:=p
    fin_cases j <;> rfl
  right_inv q:=by obtain ⟨x,I,c⟩:=q;cases I <;> rfl

theorem actualOldNativeDoubledPhysicalSum432(n:ℕ)(f:Site n × HistDoubledTwo × Fin 3→ℝ):
    (∑p:FC (RegisteredFace n),f (actualOldNativeDoubledPhysicalChart432 n p))=
      ∑q:Site n × HistDoubledTwo × Fin 3,f q:=by
  exact Fintype.sum_equiv (actualOldNativeDoubledPhysicalChart432 n) _ _ (fun p=>rfl)

variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldNativeDoubledRegisteredMixedEntry432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U Ubar:Config n)(W:Config m)(Q:RegisteredBond m→SU2)(R:ℕ)
    (p:FC (RegisteredFace n))(q:CC (RegisteredFace m)):
    let x:=actualOldNativeDoubledPhysicalChart432 n p
    let y:=actualOldNativeDoubledPhysicalChart432 m q
    (registeredOrdinaryInput S step row v U Ubar W Q R).M (.inl p) q=
      registeredOrdinaryMf S step row Ubar R x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2:=rfl

theorem actualOldNativeDoubledUncutMixedEntry432 {N M:ℕ+}
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:FC (RegisteredFace N.val))(q:CC (RegisteredFace M.val)):
    let x:=actualOldNativeDoubledPhysicalChart432 N.val p
    let y:=actualOldNativeDoubledPhysicalChart432 M.val q
    actualOldUncutFlatM432 (N:=N) (M:=M) steps step row (.inl p) q=
      actualOldUncutFlatMf432 (actualOldDiagonalHistory432 steps) step row x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2:=rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDoubledPhysicalSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDoubledUncutMixedEntry432
