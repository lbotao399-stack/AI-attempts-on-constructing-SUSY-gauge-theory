import ActualSelectedRatioOccurrence432

/-! Exact positive pre-sum over every genuine ordered ratio
interior list. Fin n positions retain repetitions and all
colors; no coefficient cancellation or physical endpoint
aggregation before absolute values. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
variable (A E:Matrix G G ℝ)

def actualOldRatioAbsMatrix432(M:Matrix G G ℝ):Matrix G G ℝ:=
  fun i j=>|M i j|

def actualOldRatioPositiveOrderedChain432(i j:G):List G→ℝ
  | []=>|A i j|
  | x::xs=>|E i x|*actualOldRatioPositiveOrderedChain432 x j xs

theorem actualOldRatioPositiveOrderedChainEq432(i j:G)(l:List G):
    |actualRatioChain A E i j l|=actualOldRatioPositiveOrderedChain432 A E i j l:=by
  induction l generalizing i with
  | nil=>rfl
  | cons x l ih=>simp [actualRatioChain,actualOldRatioPositiveOrderedChain432,abs_mul,ih]

theorem actualOldRatioPositiveOrderedChainNonneg432(i j:G)(l:List G):
    0≤actualOldRatioPositiveOrderedChain432 A E i j l:=by
  rw [←actualOldRatioPositiveOrderedChainEq432]
  exact abs_nonneg _

theorem actualOldRatioPositiveOrderedChainMatrix432(n:ℕ)(i j:G):
    (∑f:Fin n→G,actualOldRatioPositiveOrderedChain432 A E i j (List.ofFn f))=
      ((actualOldRatioAbsMatrix432 E)^n*actualOldRatioAbsMatrix432 A) i j:=by
  classical
  induction n generalizing i with
  | zero=>simp [actualOldRatioPositiveOrderedChain432,actualOldRatioAbsMatrix432]
  | succ n ih=>
    let e:(Fin (n+1)→G)≃G×(Fin n→G):=Equiv.piFinSucc (fun _=>G)
    calc
      _=∑f:G×(Fin n→G),|E i f.1|*
          actualOldRatioPositiveOrderedChain432 A E f.1 j (List.ofFn f.2):=by
        apply Fintype.sum_equiv e
        intro f
        rw [List.ofFn_succ]
        rfl
      _=∑x:G,|E i x|*
          (((actualOldRatioAbsMatrix432 E)^n*actualOldRatioAbsMatrix432 A) x j):=by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro x _
        rw [←Finset.mul_sum,ih]
      _=_:=by
        rw [pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
        rfl

theorem actualOldRatioOriginalAbsoluteFullDegree432(n:ℕ)(i j:G):
    (∑f:Fin n→G,|actualRatioChain A E i j (List.ofFn f)|)=
      ((actualOldRatioAbsMatrix432 E)^n*actualOldRatioAbsMatrix432 A) i j:=by
  simp_rw [actualOldRatioPositiveOrderedChainEq432]
  exact actualOldRatioPositiveOrderedChainMatrix432 A E n i j

end
end Step17Source.Occupied.Marked
