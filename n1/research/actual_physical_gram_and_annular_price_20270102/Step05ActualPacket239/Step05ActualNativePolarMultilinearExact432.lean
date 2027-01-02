import Step05ActualNativePolarAbsentSlot432
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Exact finite polarization of a symmetric numbered multilinear
form, including repeated physical coordinates. Expand multilinearly
over all numbered functions; absent input labels cancel by the actual
subset involution, only permutations survive. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativePolarMultilinearSum432 {V:Type}[AddCommMonoid V][Module ℝ V]
    {k:ℕ}(M:MultilinearMap ℝ (fun _:Fin k=>V) ℝ)(v:Fin k→V):
    (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*M (fun _=>∑j∈S,v j))=
      ∑σ:Equiv.Perm (Fin k),M (fun i=>v (σ i)):=by
  classical
  let T:=Fin k→Fin k
  let P:=fun (r:T)(S:Finset (Fin k))=>if ∀i,r i∈S then M (fun i=>v (r i)) else 0
  have hExpand(S:Finset (Fin k)):M (fun _=>∑j∈S,v j)=∑r:T,P r S:=by
    have h:=M.map_sum (fun (_:Fin k)(j:Fin k)=>if j∈S then v j else 0)
    simp only [←Finset.sum_filter] at h
    rw [show Finset.univ.filter (fun j:Fin k=>j∈S)=S by ext j;simp] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr:∀i,r i∈S
    · simp only [P,if_pos hr]
      congr 1
      funext i
      exact if_pos (hr i)
    · obtain ⟨i,hi⟩:=not_forall.mp hr
      simp only [P,if_neg hr]
      exact M.map_coord_zero i (by exact if_neg hi)
  have hEval(r:T):∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*P r S=
      if Function.Surjective r then M (fun i=>v (r i)) else 0:=by
    by_cases hr:Function.Surjective r
    · rw [if_pos hr]
      have hs(S:Finset (Fin k)):(∀i,r i∈S)↔S=Finset.univ:=by
        constructor
        · intro h
          apply Finset.eq_univ_of_forall
          intro j
          obtain ⟨i,rfl⟩:=hr j
          exact h i
        · rintro rfl i
          exact Finset.mem_univ _
      simp_rw [P,hs,mul_ite,mul_zero]
      rw [Finset.sum_eq_single Finset.univ]
      · simp
      · intro A _ hA
        simp [hA]
      · simp
    · rw [if_neg hr]
      obtain ⟨s,hs⟩:=not_forall.mp (show ¬∀j,∃i,r i=j from hr)
      have hmiss(i:Fin k):r i≠s:=fun hi=>hs ⟨i,hi⟩
      apply rawTopNativePolarAbsentSlot432 s
      intro S hS
      have he:(∀i,r i∈insert s S)↔∀i,r i∈S:=by
        constructor
        · intro h i
          exact (Finset.mem_insert.mp (h i)).resolve_left (hmiss i)
        · intro h i
          exact Finset.mem_insert_of_mem (h i)
      simp only [P,he]
  have hSum:(∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*M (fun _=>∑j∈S,v j))=
      ∑r:T,if Function.Surjective r then M (fun i=>v (r i)) else 0:=by
    simp_rw [hExpand,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    exact hEval r
  rw [hSum]
  let E: {r:T // Function.Surjective r}≃Equiv.Perm (Fin k):={
    toFun:=fun r=>Equiv.ofBijective r.1 ⟨Finite.injective_iff_surjective.mpr r.2,r.2⟩
    invFun:=fun e=>⟨e,e.surjective⟩
    left_inv:=fun r=>Subtype.ext rfl
    right_inv:=fun e=>Equiv.ext (fun _=>rfl) }
  rw [←Finset.sum_filter]
  rw [←Finset.sum_coe_sort]
  let hEquiv:{r:T // r∈Finset.univ.filter (fun r:T=>Function.Surjective r)}≃
      {r:T // Function.Surjective r}:=Equiv.subtypeEquivRight (fun _=>by simp)
  apply Fintype.sum_equiv (hEquiv.trans E)
  intro q
  congr 1

theorem rawTopNativePolarMultilinearExact432 {V:Type}[AddCommMonoid V][Module ℝ V]
    {k:ℕ}(M:MultilinearMap ℝ (fun _:Fin k=>V) ℝ)(v:Fin k→V)
    (hSym:∀σ:Equiv.Perm (Fin k),M (fun i=>v (σ i))=M v):
    (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*M (fun _=>∑j∈S,v j))/(k.factorial:ℝ)=M v:=by
  rw [rawTopNativePolarMultilinearSum432]
  simp_rw [hSym]
  rw [Finset.sum_const,nsmul_eq_mul]
  change (Fintype.card (Equiv.Perm (Fin k)):ℝ)*M v/(k.factorial:ℝ)=M v
  rw [Fintype.card_perm,Fintype.card_fin]
  field_simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePolarMultilinearSum432
#print axioms Step17Source.Occupied.Marked.rawTopNativePolarMultilinearExact432
