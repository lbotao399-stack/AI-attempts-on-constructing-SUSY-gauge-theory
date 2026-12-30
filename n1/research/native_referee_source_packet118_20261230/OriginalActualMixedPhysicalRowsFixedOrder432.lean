import OriginalActualMixedPhysicalRowsColumns432
import Mathlib.Tactic
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedPhysicalRowsFixedOrder432
open Sprint19 ActualFullGramWeighted851 ActualPrincipalPathPower851
 OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsWeighted432
 OriginalActualMixedPhysicalRowsBudget432 OriginalActualMixedPhysicalRowsColumns432
variable {M:Type*}
theorem splitMarks_count (l:List M): (splitMarks l).length=2^l.length:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    simp only [splitMarks,List.length_flatMap,List.length_cons,List.length_nil,pow_succ]
    simp [ih,mul_comm]

theorem splitSum_const (l:List M) (c:ℝ):
    splitSum (fun _ _=>c) (splitMarks l)=(2:ℝ)^l.length*c:=by
  unfold splitSum
  rw [show List.map (fun (_ : List M×List M)=>c) (splitMarks l)=List.replicate (splitMarks l).length c by simp]
  rw [List.sum_replicate,splitMarks_count]
  simp [nsmul_eq_mul]

def physicalCap (K t:ℝ) (u:List M):ℝ:=if u=[] then K else K*t

theorem physicalCap_nonneg (K t:ℝ) (hK:0≤K) (ht:0≤t) (u:List M):
    0≤physicalCap K t u:=by unfold physicalCap; split <;> positivity

theorem physicalCap_le (K t:ℝ) (hK:0≤K) (ht: t≤1) (u:List M):
    physicalCap K t u≤K:=by
  unfold physicalCap
  split
  · rfl
  · exact mul_le_of_le_one_right hK ht

theorem physical_mixed_row_scalar (K t:ℝ) (l:List M) (hl:l≠[])
    (hK:0≤K) (ht:0≤t) (ht1:t≤1):
    splitSum (fun u v=>physicalCap K t u*physicalCap K t v) (splitMarks l)≤
      (2:ℝ)^l.length*(K*K*t):=by
  rw [←splitSum_const]
  apply splitSum_mono
  intro p hp
  have h:=splitMarks_order l p hp
  by_cases hu:p.1=[]
  · have hv:p.2≠[]:=by
      intro hv
      have hh:=h.length_eq
      simp [hu,hv] at hh
      exact hl (by simpa using hh.symm)
    simp [physicalCap,hu,hv]
    ring_nf
    exact le_rfl
  · have he:physicalCap K t p.1=K*t:=by simp [physicalCap,hu]
    rw [he]
    have hh:=mul_le_mul_of_nonneg_left (physicalCap_le K t hK ht1 p.2) (mul_nonneg hK ht)
    exact hh.trans_eq (by ring)

theorem physical_mixed_source_scalar (K t:ℝ) (l:List M)
    (hK:0≤K) (ht:0≤t) (ht1:t≤1):
    splitSum (fun u _=>physicalCap K t u*(K*t)) (splitMarks l)≤
      (2:ℝ)^l.length*(K*K*t):=by
  rw [←splitSum_const]
  apply splitSum_mono
  intro p _
  exact (mul_le_mul_of_nonneg_right (physicalCap_le K t hK ht1 p.1) (mul_nonneg hK ht)).trans_eq (by ring)

end XuGap.OriginalActualMixedPhysicalRowsFixedOrder432
#print axioms XuGap.OriginalActualMixedPhysicalRowsFixedOrder432.splitMarks_count
#print axioms XuGap.OriginalActualMixedPhysicalRowsFixedOrder432.splitSum_const
#print axioms XuGap.OriginalActualMixedPhysicalRowsFixedOrder432.physicalCap_nonneg
#print axioms XuGap.OriginalActualMixedPhysicalRowsFixedOrder432.physicalCap_le
#print axioms XuGap.OriginalActualMixedPhysicalRowsFixedOrder432.physical_mixed_row_scalar
#print axioms XuGap.OriginalActualMixedPhysicalRowsFixedOrder432.physical_mixed_source_scalar
