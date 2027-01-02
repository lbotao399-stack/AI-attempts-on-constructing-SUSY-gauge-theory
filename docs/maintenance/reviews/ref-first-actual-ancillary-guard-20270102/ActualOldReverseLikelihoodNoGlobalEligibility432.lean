import ActualOldReverseLikelihoodOwnerRoster432

/-! The magnitude upper bound for one literal reverse H1 factor
does not need global fallback eligibility existence. If its
own eligible set is empty, every selected tag has weight zero.
This never says the reference conditional distribution is
normalized at such a field. -/
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01
variable {n m:ℕ}{S A B Box:Type*}[Fintype A][Nonempty A][Fintype B][Nonempty B]
 [Fintype Box][Nonempty Box]

theorem actualOldSiteRelativeLikelihoodNoGlobalEligibility432
    (ok:S→Config n→Site m→Prop)(eligible:S→Config n→Site m→A→Prop)
    (x:S)(U:Config n)(p:Site m)(a:A):
    0≤actualOldSiteRelativeLikelihood432 ok eligible x U p a ∧
      actualOldSiteRelativeLikelihood432 ok eligible x U p a≤Fintype.card A:=by
  classical
  by_cases hne:¬ok x U p→∃i,eligible x U p i
  · exact actualOldSiteRelativeLikelihood_bound432 ok eligible x U p a hne
  · push_neg at hne
    have hz:actualOldSiteRelativeLikelihood432 ok eligible x U p a=0:=by
      simp [actualOldSiteRelativeLikelihood432,actualOldSiteBranchWeight432,
        originalEligibleWeight944,hne.1,hne.2 a]
    rw [hz]
    exact ⟨le_rfl,Nat.cast_nonneg _⟩

variable [NeZero n][NeZero m]

theorem actualOldReverseLikelihoodValueNoGlobalEligibility432
    (JN:ℕ)
    (siteOK:S→Config n→Site m→Prop)
    (eligible:S→Config n→Site m→A→Prop)
    (bondOK:S→Config n→(Site m→A)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:Site m→A)(b:Link m→B)
    (l:ActualOldReverseLikelihoodKey432 m):
    0≤actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l ∧
      actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l≤
        Real.exp ((Fintype.card A:ℝ)+(Fintype.card B:ℝ)) := by
  have he:(Fintype.card A:ℝ)+(Fintype.card B:ℝ)≤
      Real.exp ((Fintype.card A:ℝ)+(Fintype.card B:ℝ)):=by
    linarith [Real.add_one_le_exp ((Fintype.card A:ℝ)+(Fintype.card B:ℝ))]
  rcases l with ⟨u,axis⟩
  cases axis with
  | none =>
    have h:=actualOldSiteRelativeLikelihoodNoGlobalEligibility432 siteOK eligible x U
      (actualOldLikelihoodStoredSite432 u) (a (actualOldLikelihoodStoredSite432 u))
    exact ⟨h.1,h.2.trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans he)⟩
  | some μ =>
    have h:=actualOldBondRelativeLikelihood_bound432 JN bondOK decode x U a
      (actualOldLikelihoodStoredSite432 u,μ) (b (actualOldLikelihoodStoredSite432 u,μ))
    exact ⟨h.1,h.2.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans he)⟩

end XuGap

