import OriginalActualRepairReferenceSchedule851

/-! The actual deterministic selected frame itself fits every
failed cell boundary through the rank schedule; not merely an
existential fit of the final repaired field. Same firstFit
and lower-owner predicate, actual hGeom supplied by original ξ. -/
namespace XuGap.ActualRepairReferenceSchedule851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualRepairReferenceCell851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))

theorem actualScheduleFailedSelectedBoundary432
    (U:Config n)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (hRank:∀ c e,e∈C.closure c→C.owns e≠c→rank (C.owns e)<rank c)
    (hGeom:∀ g:Frames n Cell,∀c,¬passes C U c a→
      (∀c',rank c'<rank c→passes C (repairedReference C U a g) c' (R (rank c')))→
      ∃f∈net c,boundaryFit C (repairedReference C U a g) c f (R (rank c)))
    (k:ℕ):
    ∀c,rank c<k→¬passes C U c a→
      boundaryFit C (repairedReference C U a (scheduleFrames C U a R rank net k))
        c (scheduleFrames C U a R rank net k c) (R (rank c)):=by
  classical
  induction k with
  | zero => intro c hc; omega
  | succ k ih =>
    intro c hc hpass
    let g:=scheduleFrames C U a R rank net k
    let g':=updateRank C U a R rank net k g
    change boundaryFit C (repairedReference C U a g') c (g' c) (R (rank c))
    by_cases hlt:rank c<k
    · have hprev:=ih c hlt hpass
      have hgc:g' c=g c:=by
        unfold g' updateRank
        exact if_neg (Nat.ne_of_lt hlt)
      intro e he hne
      have hl:rank (C.owns e)<k:=(hRank c e he hne).trans hlt
      rw [lowerLinkUnchanged C U a R rank net k g e hl,hgc]
      exact hprev e he hne
    · have hr:rank c=k:=by omega
      have hcan:=hGeom g c hpass (fun c' hc'=>
        scheduleFitThrough C U a R ha hR rank net hRank hGeom k c' (by omega))
      have hfit:=firstFitGood C (repairedReference C U a g) c (R (rank c)) (net c) hcan
      have hg:g' c=firstFit C (repairedReference C U a g) c (R (rank c)) (net c):=by
        simp [g',updateRank,hr]
      intro e he hne
      have hl:rank (C.owns e)<k:=by have h:=hRank c e he hne;omega
      rw [lowerLinkUnchanged C U a R rank net k g e hl,hg]
      exact hfit e he hne

end
end XuGap.ActualRepairReferenceSchedule851
#print axioms XuGap.ActualRepairReferenceSchedule851.actualScheduleFailedSelectedBoundary432
