import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
namespace XuGap
/-- Original nonnegative normalized actual mark blocks (a=p+R,b=p).
A partition product loses at most one R per telescoping term, with
all other blocks bounded by 1. -/
theorem actualShortPartitionProductBounds (l:List (ℝ×ℝ)) (τ:ℝ) (hτ:0≤τ)
    (h:∀ x∈l,0≤x.2∧x.2≤x.1∧x.1≤1∧x.1-x.2≤τ):
    0≤(l.map Prod.fst).prod∧(l.map Prod.fst).prod≤1∧
    0≤(l.map Prod.snd).prod∧(l.map Prod.snd).prod≤(l.map Prod.fst).prod∧
    (l.map Prod.fst).prod-(l.map Prod.snd).prod≤(l.length:ℝ)*τ:=by
  induction l with
  | nil=>simp
  | cons x l ih=>
    have hx:=h x (by simp)
    obtain ⟨ha,hA,hb,hBA,hDiff⟩:=ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hxa:0≤x.1:=hx.1.trans hx.2.1
    have hxb:0≤x.2:=hx.1
    have hB:(l.map Prod.snd).prod≤1:=hBA.trans hA
    refine ⟨mul_nonneg hxa ha,?_,mul_nonneg hxb hb,?_,?_⟩
    · simpa using mul_le_mul hx.2.2.1 hA ha zero_le_one
    · exact mul_le_mul hx.2.1 hBA hb hxa
    · rw [show x.1*(l.map Prod.fst).prod-x.2*(l.map Prod.snd).prod=
       (x.1-x.2)*(l.map Prod.fst).prod+x.2*((l.map Prod.fst).prod-(l.map Prod.snd).prod) by ring]
      have hfirst:(x.1-x.2)*(l.map Prod.fst).prod≤τ*1:=
        mul_le_mul hx.2.2.2 hA ha hτ
      have hlast:x.2*((l.map Prod.fst).prod-(l.map Prod.snd).prod)≤1*((l.length:ℝ)*τ):=
        mul_le_mul (hx.2.1.trans hx.2.2.1) hDiff (sub_nonneg.mpr hBA) zero_le_one
      linarith
/-- Actual source (22), all partitions of at most four labels: after
one normalization by M^|J|, error ≤5τ. No new exponential loss. -/
theorem actualShortPartitionResid (l:List (ℝ×ℝ)) (τ:ℝ) (hτ:0≤τ)
    (hk:l.length≤4)
    (h:∀ x∈l,0≤x.2∧x.2≤x.1∧x.1≤1∧x.1-x.2≤τ):
    (l.map Prod.fst).prod-(1-τ)*(l.map Prod.snd).prod≤5*τ:=by
  obtain ⟨_,ha,hb,hba,hd⟩:=actualShortPartitionProductBounds l τ hτ h
  have hh:(l.length:ℝ)≤4:=by exact_mod_cast hk
  have hh':(l.length:ℝ)*τ≤4*τ:=mul_le_mul_of_nonneg_right hh hτ
  have hb':τ*(l.map Prod.snd).prod≤τ*1:=mul_le_mul_of_nonneg_left (hba.trans ha) hτ
  nlinarith
#print axioms actualShortPartitionProductBounds
#print axioms actualShortPartitionResid
end XuGap
