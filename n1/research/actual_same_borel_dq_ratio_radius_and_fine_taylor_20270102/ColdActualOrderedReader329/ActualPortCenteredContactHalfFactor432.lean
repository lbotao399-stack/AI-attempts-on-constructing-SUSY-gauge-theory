import ActualPortCenteredContactAppendRoster432
import ActualPortCenteredContactMap432
import ActualPortCenteredContactPhase432
/-! Exact whole-half factorization from the actual shared split roster
when the auxiliary reference read factors over the two half supports.
Even-degree survival removes the true cross inversion sign. A client
must supply actual disjoint-support auxiliary factorization, not
independent same-half draws. -/
namespace Paper
open YM YM.CF Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

def actualPortCenteredAuxRead432(B:Op n)(l:List n):ℂ:=
  actualPortBerezinLight432 (actualPortGrassGaussian432 B*actualPortGrassWord432 l)/
    actualPortBerezinLight432 (actualPortGrassGaussian432 B)

theorem actualPortCenteredAuxReadEven432(B:Op n)(hn:Even (Fintype.card n))(l:List n)
    (h:actualPortCenteredAuxRead432 B l≠0):Even l.length:=by
  by_contra hodd
  exact h (by unfold actualPortCenteredAuxRead432;rw [actualPortAuxOddWordZero432 hn B l (Nat.not_even_iff_odd.mp hodd),zero_div])

theorem actualPortCenteredContactJoinFactor432(B:Op n)(hn:Even (Fintype.card n))
    (t s:ActualPortCenteredSplitTerm432 n)
    (hf:actualPortCenteredAuxRead432 B (t.r++s.r)=
      actualPortCenteredAuxRead432 B t.r*actualPortCenteredAuxRead432 B s.r):
    actualPortCenteredContactTerm432 B (actualPortCenteredSplitJoin432 t s)=
      actualPortCenteredContactTerm432 B t*actualPortCenteredContactTerm432 B s:=by
  have hword:actualPortGrassWord432 (t.l++s.l)=actualPortGrassWord432 t.l*actualPortGrassWord432 s.l:=by
    simp [actualPortGrassWord432,List.map_append,List.prod_append]
  unfold actualPortCenteredContactTerm432 actualPortCenteredSplitJoin432
  simp only [mul_div_assoc]
  change ((t.c*s.c*(-1:ℂ)^(t.r.length*s.l.length))*actualPortCenteredAuxRead432 B (t.r++s.r)) •
    actualPortGrassWord432 (t.l++s.l)=
      (t.c*actualPortCenteredAuxRead432 B t.r) • actualPortGrassWord432 t.l*
        (s.c*actualPortCenteredAuxRead432 B s.r) • actualPortGrassWord432 s.l
  -- The original definition associates c*numerator/denominator;
  -- express it as c*(numerator/denominator) before the join proof.
  rw [hf,hword,smul_mul_smul_comm]
  by_cases ht:actualPortCenteredAuxRead432 B t.r=0
  · simp [ht]
  · have he:=actualPortCenteredAuxReadEven432 B hn t.r ht
    have hs:Even (t.r.length*s.l.length):=he.mul_right _
    rw [hs.neg_one_pow,mul_one]
    congr 1
    ring

theorem actualPortCenteredContactAppendHalfFactor432(B:Op n)(hn:Even (Fintype.card n))(a b:ℂ)(l r:List n)
    (hf:∀t∈actualPortCenteredSplitExpand432 a b l,∀s∈actualPortCenteredSplitExpand432 a b r,
      actualPortCenteredAuxRead432 B (t.r++s.r)=actualPortCenteredAuxRead432 B t.r*actualPortCenteredAuxRead432 B s.r):
    actualPortCenteredContactMap432 B a b (l++r)=
      actualPortCenteredContactMap432 B a b l*actualPortCenteredContactMap432 B a b r:=by
  unfold actualPortCenteredContactMap432
  rw [actualPortCenteredSplitAppendRoster432]
  generalize actualPortCenteredSplitExpand432 a b l = L at *
  generalize actualPortCenteredSplitExpand432 a b r = R at *
  induction L with
  | nil=>simp
  | cons t L ih=>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_cons,List.sum_cons]
    rw [ih (fun u hu=>hf u (by simp [hu])),add_mul]
    congr 1
    rw [←actualPortListMulMapSum432 (actualPortCenteredContactTerm432 B t)]
    congr 1
    apply List.map_congr_left
    intro s hs
    exact actualPortCenteredContactJoinFactor432 B hn t s (hf t (by simp) s hs)

end
end Paper
#print axioms Paper.actualPortCenteredContactJoinFactor432
#print axioms Paper.actualPortCenteredContactAppendHalfFactor432
