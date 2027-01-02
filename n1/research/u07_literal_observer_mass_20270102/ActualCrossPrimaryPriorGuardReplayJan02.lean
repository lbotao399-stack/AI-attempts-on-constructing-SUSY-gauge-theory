import ActualCrossPrimaryCProtectedReplayJan02
import ActualOldOccupiedPhysicalGuardedPrior432

/-! Cross-primary genuine physical hard/interior guard radius,
same prior E/K raw good predicates, actual complete previous
owned coefficient still via chronological hPrevLocal. Actual
used noise radius compares only the physically saturated
link/color sub-roster, not entire Used sets. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I J R:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][Fintype R]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (A':ActualOrdinaryHeldPhysicalCoordinates N J R)
variable (z:A.used→ℝ)(z':A'.used→ℝ)

/-- One original physically addressed Used coordinate. No
extra value is invented for a physically absent color. -/
def actualUsedNoiseCoordinateJan02(e:Link N.val)(c:Fin 3):ℝ:=
  if h:∃i:A.used,A.w.loc i.val=(e,c) then z (Classical.choose h) else 0

theorem actualUsedNoiseRadiusColorSumJan02(e:Link N.val):
    actualOldOccupiedUsedNoiseRadius432 A z e=
      Real.sqrt (∑c:Fin 3,(actualUsedNoiseCoordinateJan02 A z e c)^2):=by
  classical
  unfold actualOldOccupiedUsedNoiseRadius432
  congr 1
  let F:=Finset.univ.filter (fun i:A.used=>(A.w.loc i.val).1=e)
  let color:=fun i:A.used=>(A.w.loc i.val).2
  have hsum:(∑i:A.used,if (A.w.loc i.val).1=e then (z i)^2 else 0)=
    ∑i∈F,(z i)^2:=by simp [F,Finset.sum_filter]
  rw [hsum]
  have hinj:∀i∈F,∀j∈F,color i=color j→i=j:=by
    intro i hi j hj h
    apply Subtype.ext
    apply A.w.loc.injective
    exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) h
  have hpres:∀i∈F,actualUsedNoiseCoordinateJan02 A z e (color i)=z i:=by
    intro i hi
    have hm:∃j:A.used,A.w.loc j.val=(e,color i):=⟨i,Prod.ext (Finset.mem_filter.mp hi).2 rfl⟩
    unfold actualUsedNoiseCoordinateJan02
    rw [dif_pos hm]
    congr 1
    apply Subtype.ext
    apply A.w.loc.injective
    exact (Classical.choose_spec hm).trans (Prod.ext (Finset.mem_filter.mp hi).2 rfl).symm
  have hzero:∀c∉F.image color,actualUsedNoiseCoordinateJan02 A z e c=0:=by
    intro c hc
    unfold actualUsedNoiseCoordinateJan02
    rw [dif_neg (fun ⟨i,hi⟩=>hc (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.fst hi⟩,congrArg Prod.snd hi⟩))]
  calc
    _=∑i∈F,(actualUsedNoiseCoordinateJan02 A z e (color i))^2:=
      Finset.sum_congr rfl (fun i hi=>by rw [hpres i hi])
    _=∑c∈F.image color,(actualUsedNoiseCoordinateJan02 A z e c)^2:=by
      rw [Finset.sum_image hinj]
    _=_:=Finset.sum_subset (Finset.subset_univ _) (fun c _ hc=>by simp [hzero c hc])

theorem actualCrossUsedNoiseRadiusJan02(e:Link N.val)
    (hm:∀c:Fin 3,(∃i:A.used,A.w.loc i.val=(e,c))↔
      (∃j:A'.used,A'.w.loc j.val=(e,c)))
    (hz:∀i:A.used,∀j:A'.used,A.w.loc i.val=A'.w.loc j.val→z i=z' j):
    actualOldOccupiedUsedNoiseRadius432 A z e=
      actualOldOccupiedUsedNoiseRadius432 A' z' e:=by
  rw [actualUsedNoiseRadiusColorSumJan02 A z e,actualUsedNoiseRadiusColorSumJan02 A' z' e]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  unfold actualUsedNoiseCoordinateJan02
  by_cases hi:∃i:A.used,A.w.loc i.val=(e,c)
  · have hj:∃j:A'.used,A'.w.loc j.val=(e,c):=(hm c).mp hi
    rw [dif_pos hi,dif_pos hj]
    exact hz _ _ ((Classical.choose_spec hi).trans (Classical.choose_spec hj).symm)
  · rw [dif_neg hi,dif_neg (fun hj=>hi ((hm c).mpr hj))]

theorem actualCrossHeldRadiusJan02(e:Link N.val)
    (ha:∀c,actualCOuterHeldA A z (e,c)=actualCOuterHeldA A' z' (e,c)):
    actualOldOccupiedHeldPhysicalRadius432 A z e=
      actualOldOccupiedHeldPhysicalRadius432 A' z' e:=by
  unfold actualOldOccupiedHeldPhysicalRadius432
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [←actualCOuterHeldA,←actualCOuterHeldA,ha c]

/-- Same true E support or K outside-good set and its full
incident face roster, with the actual local hard/int link
arguments and original coefficient read, gives equal raw
guard factors. This is independent of any whole active-set
cardinality and preserves the actual negative flag tests. -/
theorem actualCrossPriorHardProductJan02(S:Finset (Link N.val))(χ:Link N.val→ℝ→ℝ)
    (ha:∀e∈S,∀c,actualCOuterHeldA A z (e,c)=actualCOuterHeldA A' z' (e,c)):
    actualOldOccupiedHardProduct432 A χ S z=
      actualOldOccupiedHardProduct432 A' χ S z':=by
  unfold actualOldOccupiedHardProduct432
  apply Finset.prod_congr rfl
  intro e he
  rw [actualCrossHeldRadiusJan02 A A' z z' e (ha e he)]

theorem actualCrossPriorIntProductJan02(S:Finset (Link N.val))(χ:Link N.val→ℝ→ℝ)
    (hm:∀e∈S,∀c:Fin 3,(∃i:A.used,A.w.loc i.val=(e,c))↔
      (∃j:A'.used,A'.w.loc j.val=(e,c)))
    (hz:∀i:A.used,∀j:A'.used,A.w.loc i.val=A'.w.loc j.val→z i=z' j):
    actualOldOccupiedIntProduct432 A χ S z=
      actualOldOccupiedIntProduct432 A' χ S z':=by
  unfold actualOldOccupiedIntProduct432
  apply Finset.prod_congr rfl
  intro e he
  rw [actualCrossUsedNoiseRadiusJan02 A A' z z' e (hm e he) hz]

end
end Step17Source.Occupied.Marked
