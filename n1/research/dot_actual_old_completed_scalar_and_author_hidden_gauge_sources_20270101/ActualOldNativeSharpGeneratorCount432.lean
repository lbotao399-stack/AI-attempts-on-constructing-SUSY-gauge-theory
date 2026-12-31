import ActualOldNativeSharpFaceGenerator432

/-! Full original sharp count invariant under actual native
reflection and coordinate exchange, not only gauge density.
Use finite sum over both orientations with diagonal zero;
no transformed nonphysical ordered-face marker. Source-only. -/
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldNativePositiveCountPlanes432(η:ℝ)(U:Config n):
    (actualOldStartupFailed432 η U).card=
      ∑i:Fin 4,∑j:Fin 4,if i<j then actualOldNativePlaneFail432 η U i j else 0:=by
  classical
  rw [actualOldSharpCountNatEq432]
  simp only [Fintype.sum_prod_type,actualOldSharpFailureIndicatorNat432]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:i<j
  · simp [actualOldStartupFailed432,h,actualOldNativePlaneFail432,
      actualOldNativeFaceFail432,actualOldNativeFaceChord432]
  · simp [actualOldStartupFailed432,h]

theorem actualOldNativeTwiceCount432(η:ℝ)(U:Config n):
    2*(actualOldStartupFailed432 η U).card=
      ∑i:Fin 4,∑j:Fin 4,if i≠j then actualOldNativePlaneFail432 η U i j else 0:=by
  have h(i j:Fin 4):
      (if i≠j then actualOldNativePlaneFail432 η U i j else 0)=
        (if i<j then actualOldNativePlaneFail432 η U i j else 0)+
        (if j<i then actualOldNativePlaneFail432 η U j i else 0):=by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,not_lt_of_ge h.le]
    · subst j
      simp
    · simp [h,h.ne',not_lt_of_ge h.le,actualOldNativePlaneFailSwap432 η U i j]
  simp_rw [h,Finset.sum_add_distrib]
  rw [show (∑i:Fin 4,∑j:Fin 4,if j<i then actualOldNativePlaneFail432 η U j i else 0)=
      ∑i:Fin 4,∑j:Fin 4,if i<j then actualOldNativePlaneFail432 η U i j else 0 from Finset.sum_comm]
  rw [actualOldNativePositiveCountPlanes432,two_mul]

theorem actualOldNativeMirrorCount432(η:ℝ)(U:Config n)(μ:Fin 4):
    actualOldSharpCount432 η (mirrored μ U)=actualOldSharpCount432 η U:=by
  apply Fin.ext
  change (actualOldStartupFailed432 η (mirrored μ U)).card=(actualOldStartupFailed432 η U).card
  have h:2*(actualOldStartupFailed432 η (mirrored μ U)).card=
      2*(actualOldStartupFailed432 η U).card:=by
    rw [actualOldNativeTwiceCount432,actualOldNativeTwiceCount432]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h:i=j
    · simp [h]
    · simp [h,actualOldNativePlaneFailMirror432 η U μ i j h]
  omega

theorem actualOldNativeRenameCount432(η:ℝ)(U:Config n)(p:Equiv.Perm (Fin 4)):
    actualOldSharpCount432 η (renameLinks p U)=actualOldSharpCount432 η U:=by
  apply Fin.ext
  change (actualOldStartupFailed432 η (renameLinks p U)).card=(actualOldStartupFailed432 η U).card
  have h:2*(actualOldStartupFailed432 η (renameLinks p U)).card=
      2*(actualOldStartupFailed432 η U).card:=by
    rw [actualOldNativeTwiceCount432,actualOldNativeTwiceCount432]
    simp_rw [actualOldNativePlaneFailRename432]
    have hne(i j:Fin 4):i≠j↔p i≠p j:=not_congr p.injective.eq_iff
    simp_rw [hne]
    simp_rw [Equiv.sum_comp p (fun j=>if _ then _ else _)]
    exact Equiv.sum_comp p (fun i=>∑j:Fin 4,if i≠j then actualOldNativePlaneFail432 η U i j else 0)
  omega

end XuGap
