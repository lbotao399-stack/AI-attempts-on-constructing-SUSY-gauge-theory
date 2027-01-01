import ActualOldHistoryCurrentColumnEndpointExact432

/-! Exact positive ordered-column label cardinality.
The converse endpoint existence gives the original
residue fiber, not merely an upper bound. All 24
order labels and every original tuple kept. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}(L k:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local notation "Choice"=>ActualFirstVariablePathChoice L (k+1)

def actualOldCurrentColumnFineExactEquiv432(x:SpinSite N):
    {q:SpinSite M×Choice//actualOldCurrentColumnEndpointMatch432 L k x q.1 q.2}≃
      ({d:ActualFirstVariableOffsetChoice L (k+1)//
        actualOldColumnOffsetResidue432 L (k+1) d=actualOldCurrentColumnRequiredResidue432 L hL hNM x.1}×
        Equiv.Perm (Fin 4)) where
  toFun q:=⟨⟨q.val.2.1,actualOldCurrentColumnEndpointResidue432 L k hL hNM x q.val.1 q.val.2 q.property⟩,
    q.val.2.2⟩
  invFun q:=
    let p:Choice:=(q.1.val,q.2)
    let hex:=actualOldCurrentColumnFineResidueEndpoint432 L k hL hNM x p q.1.property
    ⟨(Classical.choose hex,p),(Classical.choose_spec hex).1⟩
  left_inv q:=by
    apply Subtype.ext
    apply Prod.ext
    · let hex:=actualOldCurrentColumnFineResidueEndpoint432 L k hL hNM x q.val.2
        (actualOldCurrentColumnEndpointResidue432 L k hL hNM x q.val.1 q.val.2 q.property)
      exact ((Classical.choose_spec hex).2 q.val.1 q.property).symm
    · rfl
  right_inv q:=by apply Prod.ext;apply Subtype.ext;rfl;rfl

def actualOldCurrentColumnCoarseExactEquiv432(y:SpinSite M):
    {q:SpinSite N×Choice//actualOldCurrentColumnEndpointMatch432 L k q.1 y q.2}≃Choice where
  toFun q:=q.val.2
  invFun p:=
    let hex:=actualOldCurrentColumnCoarseAllChoiceEndpoint432 L k hL y p
    ⟨(Classical.choose hex,p),(Classical.choose_spec hex).1⟩
  left_inv q:=by
    apply Subtype.ext
    apply Prod.ext
    · let hex:=actualOldCurrentColumnCoarseAllChoiceEndpoint432 L k hL y q.val.2
      exact ((Classical.choose_spec hex).2 q.val.1 q.property).symm
    · rfl
  right_inv p:=rfl

theorem actualOldCurrentColumnFineRowCardExact432(x:SpinSite N):
    Fintype.card {q:SpinSite M×Choice//actualOldCurrentColumnEndpointMatch432 L k x q.1 q.2}
      =24*L^(4*k):=by
  classical
  rw [Fintype.card_congr (actualOldCurrentColumnFineExactEquiv432 L k hL hNM x),
    Fintype.card_prod,actualOldColumnResidueFiberCard432 L k hL]
  norm_num [Fintype.card_perm,mul_comm]

theorem actualOldCurrentColumnCoarseColumnCardExact432(y:SpinSite M):
    Fintype.card {q:SpinSite N×Choice//actualOldCurrentColumnEndpointMatch432 L k q.1 y q.2}
      =24*L^(4*(k+1)):=by
  classical
  rw [Fintype.card_congr (actualOldCurrentColumnCoarseExactEquiv432 L k hL y)]
  simp [ActualFirstVariablePathChoice,ActualFirstVariableOffsetChoice,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_perm,←pow_mul,mul_comm]

end
end Step17Source.Occupied.Marked
