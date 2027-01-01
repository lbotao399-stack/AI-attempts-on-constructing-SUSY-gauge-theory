import Mathlib

/-! Fixed actual finite original ratio ticket roster. Any two
selections with the same physical block image are joined by
single genuine ticket additions/removals without emptying a block.
This is a finite selection statement, not an assertion of
numerical covariance for one chosen ratio factor. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
variable {T Q:Type}[DecidableEq T][DecidableEq Q](p:T→Q)

theorem actualOldRatioImageInsertEq432 (S:Finset T)(t:T)
    (ht:p t∈S.image p):(insert t S).image p=S.image p:=by
  rw [Finset.image_insert,Finset.insert_eq_of_mem ht]

/-- Any pointwise ratio-omitted observer equality for each single
actual added ticket in an already-present physical block extends
to arbitrary finite selections in that same image. Observer
values may themselves be functions on the SAME common Used
chart; equality here must be pointwise (or a genuine common AE
class), not equality of bare integrated averages. -/
theorem actualOldRatioNonemptyFiberInsertionConnectivity432 {V:Type}
    (observe:Finset T→V)
    (hInsert:∀S:Finset T,∀t:T,t∉S→p t∈S.image p→observe (insert t S)=observe S)
    (S S':Finset T)(hI:S.image p=S'.image p):
    observe S=observe S':=by
  classical
  have hAdd (A B:Finset T)(hB:B.image p⊆A.image p):observe (A∪B)=observe A:=by
    induction B using Finset.induction_on with
    | empty=>simp
    | @insert t B htb ih=>
      have hSub:B.image p⊆A.image p:=by
        intro q hq
        exact hB (Finset.mem_image.mpr (by
          obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hq
          exact ⟨b,Finset.mem_insert_of_mem hb,he⟩))
      rw [Finset.union_insert]
      by_cases hmem:t∈A∪B
      · rw [Finset.insert_eq_of_mem hmem,ih hSub]
      · rw [hInsert (A∪B)t hmem,ih hSub]
        apply Finset.mem_image.mpr
        obtain ⟨a,ha,he⟩:=Finset.mem_image.mp
          (hB (Finset.mem_image_of_mem p (Finset.mem_insert_self t B)))
        exact ⟨a,Finset.mem_union_left _ ha,he⟩
  have h1:=hAdd S S' (by rw [hI])
  have h2:=hAdd S' S (by rw [hI])
  rw [Finset.union_comm] at h2
  exact h1.symm.trans h2

end Step17Source.Occupied.Marked
