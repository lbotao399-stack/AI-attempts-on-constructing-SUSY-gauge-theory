import OriginalActualRepairColorWord851
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

/-! Direct original four-color empty-side insertion identity.
One forbidden head color costs its literal B (x) in the endpoint
deletion; the middle-deletion count is three. The net increment
is +2, not the uniform proper coloring law. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators

noncomputable def leadSum (w:List Color):ℕ:=∑ b:Color,B (b::w)

theorem leadBad (w:List Color)(h:¬Proper w):leadSum w=0:=by
  unfold leadSum
  apply Finset.sum_eq_zero
  intro b _
  exact Bbad _ (fun hb=>h (properTail b w hb))

theorem repeatHeadBad (a:Color)(w:List Color):B (a::a::w)=0:=by
  apply Bbad
  simp [proper_cons_cons]

theorem listFinsetSumComm {α:Type}(s:Finset Color)(L:List α)(f:Color→α→ℕ):
    (∑ b∈s,(L.map (f b)).sum)=(L.map (fun x=>∑ b∈s,f b x)).sum:=by
  induction L with
  | nil=>simp
  | cons a L ih=>simp [Finset.sum_add_distrib,ih]

theorem leadRec (a:Color)(w:List Color)(h:Proper (a::w)):
    leadSum (a::w)+B (a::w)=3*B (a::w)+leadSum w+
      ((deletions w).map (fun y=>leadSum (a::y))).sum:=by
  classical
  have hall(b:Color)(hb:b∈Finset.univ.erase a):
      B (b::a::w)=B (a::w)+B (b::w)+((deletions w).map (fun y=>B (b::a::y))).sum:=by
    have hne:b≠a:=(Finset.mem_erase.mp hb).1
    have hp:Proper (b::a::w):=(proper_cons_cons b a w).2 ⟨hne,h⟩
    rw [Brec b (a::w) hp]
    simp [deletions,List.map_map,Function.comp_def]
    omega
  have hz:leadSum (a::w)=∑ b∈Finset.univ.erase a,B (b::a::w):=by
    unfold leadSum
    have hsplit:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun b:Color=>B (b::a::w))
      (Finset.mem_univ a)
    simpa [repeatHeadBad] using hsplit.symm
  have hone:(∑ b∈Finset.univ.erase a,B (b::w))+B (a::w)=leadSum w:=
    Finset.sum_erase_add (s:=Finset.univ) (f:=fun b:Color=>B (b::w)) (Finset.mem_univ a)
  have htail(y:List Color):(∑ b∈Finset.univ.erase a,B (b::a::y))=leadSum (a::y):=by
    unfold leadSum
    have hsplit:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun b:Color=>B (b::a::y))
      (Finset.mem_univ a)
    simpa [repeatHeadBad] using hsplit
  rw [hz,Finset.sum_congr rfl hall,Finset.sum_add_distrib,Finset.sum_add_distrib,
      listFinsetSumComm]
  simp_rw [htail]
  have hcard:(Finset.univ.erase a).card=3:=by simp
  rw [Finset.sum_const,hcard,nsmul_eq_mul]
  omega

theorem actualLeadingDeletion (w:List Color):
    leadSum w=(4+2*w.length)*B w:=by
  induction hn:w.length using Nat.strong_induction_on generalizing w with
  | h n ih=>
    cases w with
    | nil=>
      simp at hn
      subst n
      simp [leadSum,Bsingle,Bempty]
    | cons a w=>
      by_cases hp:Proper (a::w)
      · have hrec:=leadRec a w hp
        have hBw:=Brec a w hp
        have hwlen:w.length<n:=by simp at hn; omega
        have hw:=ih w.length hwlen w rfl
        have htail:((deletions w).map (fun y=>leadSum (a::y))).sum =
            (4+2*w.length)*((deletions w).map (fun y=>B (a::y))).sum:=by
          rw [←List.sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro y hy
          have hd:=deletionLength w y hy
          have hlen:(a::y).length<n:=by simp at hn ⊢; omega
          have hh:=ih (a::y).length hlen (a::y) rfl
          simpa [show (a::y).length=w.length by simpa using hd] using hh
        rw [hw,htail] at hrec
        rw [←hn]
        simp only [List.length_cons]
        have hmul:(4+2*w.length)*B (a::w)=(4+2*w.length)*B w+
            (4+2*w.length)*((deletions w).map (fun y=>B (a::y))).sum:=by rw [hBw,Nat.mul_add]
        rw [show (4+2*(w.length+1))*B (a::w)=2*B (a::w)+(4+2*w.length)*B (a::w) by ring]
        omega
      · rw [leadBad _ hp,Bbad _ hp,mul_zero]

end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.leadRec
#print axioms XuGap.ActualRepairColorWord851.actualLeadingDeletion
