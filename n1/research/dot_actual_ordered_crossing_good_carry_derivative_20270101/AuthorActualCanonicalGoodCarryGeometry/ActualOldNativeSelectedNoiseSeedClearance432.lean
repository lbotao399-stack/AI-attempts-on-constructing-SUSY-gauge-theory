import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeAllChannelDQCanonicalRadius432

/-! Actual selected noise row implies a real active stored link in its
native mapped complete read potential. The canonical active mask gives
clearance 10r from every actual seed site. The same row's true support
radius transfers this to actual signed coarse root and all local
registered reads, without assuming a Boolean selector means weak. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(L:ℕ)(r:ℝ)(tree:Link N.val→Bool)

theorem actualOldNativeActivePhysicalParentFar432(e:Link N.val)
    (ha:actualActiveLink sites L r tree e=true)(s:Seed)(y:NativeSite M.val)(hy:y∈sites s):
    10*r<dist (nativeCenteredParent (m:=M.val) L e.1) y ∧
    10*r<dist (nativeCenteredParent (m:=M.val) L (advance e.1 e.2)) y:=by
  classical
  have h:tree e=false ∧ actualFrozenLink sites L r tree e=false:=by
    simpa [actualActiveLink] using ha
  constructor
  · by_contra hn
    have hh:dist (nativeCenteredParent (m:=M.val) L e.1) y≤10*r:=le_of_not_gt hn
    have hf:actualFrozenLink sites L r tree e=true:=by
      simp only [actualFrozenLink,decide_eq_true_eq]
      exact ⟨h.1,s,y,hy,Or.inl hh⟩
    rw [h.2] at hf
    contradiction
  · by_contra hn
    have hh:dist (nativeCenteredParent (m:=M.val) L (advance e.1 e.2)) y≤10*r:=le_of_not_gt hn
    have hf:actualFrozenLink sites L r tree e=true:=by
      simp only [actualFrozenLink,decide_eq_true_eq]
      exact ⟨h.1,s,y,hy,Or.inr hh⟩
    rw [h.2] at hf
    contradiction

local notation "H"=>ActualOldNativeAffineChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)

set_option maxHeartbeats 2000000 in
theorem actualOldNativeSelectedNoiseAnchorFar432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (h:H)(b:Link M.val)
    (hsel:actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h b=true)
    (s:Seed)(y:NativeSite M.val)(hy:y∈sites s):
    10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2<
      dist (toNativeSite (actualOldNativeAffineSignedSite432 h b.1)) y:=by
  classical
  unfold actualOldNativeAffineSelectNoise432 actualGeneratedSelectedRow at hsel
  obtain ⟨e,he,ha⟩:=of_decide_eq_true hsel
  obtain ⟨old,ho,heq⟩:=Finset.mem_image.mp he
  let q:ActualOldOrdinaryNativeCol432 N:=(e,0)
  have hread:let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h b
    actualOldNativeAffineSignedStoredInv432 h q.1∈
      actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis:=by
    dsimp [q]
    rw [←heq,actualOldNativeAffineSignedStoredInvLeft432]
    exact ho
  have hd:=actualOldNativeAllChannelDQCanonicalRadius432 (hNM:=hNM) T V P hLift h b 0 q hread
  change dist (toNativeSite (actualOldNativeAffineSignedSite432 h b.1))
    (nativeCenteredParent (m:=M.val) step.L e.1)≤_ at hd
  have hf:10*r<dist (nativeCenteredParent (m:=M.val) step.L e.1) y:=
    (actualOldNativeActivePhysicalParentFar432 sites step.L r tree e ha s y hy).1
  have htri:=dist_triangle (nativeCenteredParent (m:=M.val) step.L e.1)
    (toNativeSite (actualOldNativeAffineSignedSite432 h b.1)) y
  rw [dist_comm (nativeCenteredParent (m:=M.val) step.L e.1)
    (toNativeSite (actualOldNativeAffineSignedSite432 h b.1))] at htri
  linarith

theorem actualOldNativeSelectedNoiseLocalBallSeedClearance432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (h:H)(b:Link M.val)
    (hsel:actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h b=true)
    (z:NativeSite M.val)(R:ℝ)
    (hz:dist (toNativeSite (actualOldNativeAffineSignedSite432 h b.1)) z≤R)
    (s:Seed)(y:NativeSite M.val)(hy:y∈sites s):
    10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2-R<dist z y:=by
  have hs:=actualOldNativeSelectedNoiseAnchorFar432 (hNM:=hNM) sites r tree T V P hLift h b hsel s y hy
  have ht:=dist_triangle (toNativeSite (actualOldNativeAffineSignedSite432 h b.1)) z y
  linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseAnchorFar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseLocalBallSeedClearance432
