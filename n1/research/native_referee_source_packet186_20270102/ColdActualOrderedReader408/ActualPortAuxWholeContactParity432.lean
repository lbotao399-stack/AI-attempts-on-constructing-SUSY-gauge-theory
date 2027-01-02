import ActualPortAuxContactWordExact432
import ActualPortCenteredContactPhase432
/-! Actual whole canonical contact preserves the total Grassmann parity:
only even auxiliary occupations survive the same even-dimensional
fixed reference, for every word (including repeated generators). -/
namespace Paper
open YM YM.CF Matrix Finset Module
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortCenteredSplitLength432(a b:ℂ)(l:List n)(t:ActualPortCenteredSplitTerm432 n)
    (ht:t∈actualPortCenteredSplitExpand432 a b l):
    t.l.length+t.r.length=l.length:=by
  induction l generalizing t with
  | nil=>simp [actualPortCenteredSplitExpand432] at ht;subst t;rfl
  | cons i l ih=>
    simp only [actualPortCenteredSplitExpand432,List.mem_append,List.mem_map] at ht
    obtain ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩:=ht
    · have h:=ih r hr
      simp [actualPortCenteredSplitL432]
      omega
    · have h:=ih r hr
      simp [actualPortCenteredSplitR432]
      omega
theorem actualPortWholeContactParityWord432(B:Op n)
    (hB:actualPortBerezinLight432 (actualPortGrassGaussian432 B)≠0)
    (hEven:Even (Fintype.card n))(l:List n):
    actualPortGrassParity432 (actualPortAuxWholeContactPoly432 B (actualPortGrassWord432 l))=
      (-1:ℂ)^l.length • actualPortAuxWholeContactPoly432 B (actualPortGrassWord432 l):=by
  rw [actualPortContactWholeWord432 B hB]
  unfold actualPortCenteredContactMap432
  have hterm:∀t∈actualPortCenteredSplitExpand432 1 1 l,
      actualPortGrassParity432 (actualPortCenteredContactTerm432 B t)=
        (-1:ℂ)^l.length • actualPortCenteredContactTerm432 B t:=by
    intro t ht
    unfold actualPortCenteredContactTerm432
    rw [map_smul,actualPortGrassWordParity432,smul_smul,smul_smul]
    by_cases h:Even t.r.length
    · have hlen:=actualPortCenteredSplitLength432 1 1 l t ht
      have hp:(-1:ℂ)^l.length=(-1:ℂ)^t.l.length:=by rw [←hlen,pow_add,h.neg_one_pow,mul_one]
      rw [hp,mul_comm]
    · rw [actualPortAuxOddWordZero432 hEven B t.r (Nat.not_even_iff_odd.mp h)]
      simp
  generalize actualPortCenteredSplitExpand432 1 1 l=t at *
  induction t with
  | nil=>simp
  | cons r t ih=>
    simp only [List.map_cons,List.sum_cons,map_add,smul_add]
    rw [hterm r (by simp),ih (fun q hq=>hterm q (by simp [hq]))]
end
end Paper
#print axioms Paper.actualPortWholeContactParityWord432
