import OriginalActualMixedPhysicalRowsFixedOrder432
/-! Proof-only finite-order cutoff of a literal ordered family.
The actual mixedGram and mixedSource at any demanded l with
|l|≤K are unchanged because every ordered split has sublist
length ≤|l|. No claim about derivatives of the cutoff family. -/
noncomputable section
namespace XuGap.OriginalActualMixedPhysicalRows432
open Sprint19 ActualSelectedGramWindowBinding851
open scoped BigOperators
variable {M:Type*}{I G R:Type}[Fintype G][DecidableEq G][Fintype R]

def actualMixedRowsTruncate432(K:ℕ)(F:List M→Rows G R)(p:List M):Rows G R:=
  if p.length≤K then F p else ⟨fun _ _=>0,fun _=>0⟩

theorem actualMixedRowsTruncateEq432(K:ℕ)(F:List M→Rows G R)(p:List M)(hp:p.length≤K):
    actualMixedRowsTruncate432 K F p=F p:=by simp [actualMixedRowsTruncate432,hp]

theorem actualMixedRowsTruncateGram432(w:Windows I G)(F:List M→Rows G R)(K:ℕ)(l:List M)(hl:l.length≤K):
    mixedGram w (actualMixedRowsTruncate432 K F) l=mixedGram w F l:=by
  ext x y
  unfold mixedGram
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  unfold splitSum
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlen: p.1.length+p.2.length=l.length:=by simpa using (splitMarks_order l p hp).length_eq
  dsimp only
  rw [actualMixedRowsTruncateEq432 _ _ _ (by omega),actualMixedRowsTruncateEq432 _ _ _ (by omega)]

theorem actualMixedRowsTruncateSource432(w:Windows I G)(F:List M→Rows G R)(K:ℕ)(l:List M)(hl:l.length≤K):
    mixedSource w (actualMixedRowsTruncate432 K F) l=mixedSource w F l:=by
  funext x
  unfold mixedSource
  apply Finset.sum_congr rfl
  intro r _
  unfold splitSum
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlen: p.1.length+p.2.length=l.length:=by simpa using (splitMarks_order l p hp).length_eq
  dsimp only
  rw [actualMixedRowsTruncateEq432 _ _ _ (by omega),actualMixedRowsTruncateEq432 _ _ _ (by omega)]

end XuGap.OriginalActualMixedPhysicalRows432
#print axioms XuGap.OriginalActualMixedPhysicalRows432.actualMixedRowsTruncateGram432
#print axioms XuGap.OriginalActualMixedPhysicalRows432.actualMixedRowsTruncateSource432
