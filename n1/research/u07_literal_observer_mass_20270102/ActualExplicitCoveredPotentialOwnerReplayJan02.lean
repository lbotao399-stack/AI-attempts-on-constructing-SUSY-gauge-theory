import ActualCrossOwnerLocalProfileReplayJan02
import ActualExplicitOriginalPackingCompatibilityJan02

/-! Actual coverage bit on the entire owner hull before profile
suppression. It is not enough to know equality on surviving
coverage-test labels, because a previously suppressed q may be
restored by removal of a selected K. Original K support and
genuine component disjointness pay this negative query. Source
candidate, no strict replay. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}{K Γ:Type}[DecidableEq K][DecidableEq Γ]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (P:ActualExplicitOriginalPackingJan02 N K)
variable (Kall:Finset K)(kc:K→Γ)(support:Γ→Finset (NativeSite M.val))
variable (L:ℕ)
variable (hsep:∀c d,c≠d→Disjoint (support c) (support d))
variable (hK:∀k∈Kall,∀x∈P.original k,nativeCenteredParent (m:=M.val) L x∈support (kc k))

/-- No assumption of matching global K population. Only exact
component's selected actual K fiber and the parent of the
potential physical query. -/
theorem actualExplicitCoveredBoolFiberReplayJan02(c:Γ)(x:Site N.val)
    (hread:nativeCenteredParent (m:=M.val) L x∈support c):
    actualExplicitOriginalCoveredJan02 P Kall x=
      actualExplicitOriginalCoveredJan02 P (Kall.filter fun k=>kc k=c) x:=by
  classical
  unfold actualExplicitOriginalCoveredJan02
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Finset.mem_filter]
  constructor
  · rintro ⟨k,hk,hx⟩
    have hc:kc k=c:=by
      by_contra hn
      exact Finset.disjoint_left.mp (hsep _ _ hn) (hK k hk x hx) hread
    exact ⟨k,⟨hk,hc⟩,hx⟩
  · rintro ⟨k,hk,hx⟩
    exact ⟨k,hk.1,hx⟩

variable {Seed:Type}[Fintype Seed]
variable [PseudoMetricSpace (NativeSite M.val)]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:0≤r)
variable (o:originalFullSeedComponent851 sites r)(c:Γ)
variable (hOwner:∀s,originalFullSeedOwner851 sites r s=o→
  originalFullSeedHalo851 sites r s⊆support c)

/-- Actual potential q anchor before suppression obeys the
original radius ≤304r and the literal owner H500 support.
This pays both a positive and a negative original K membership
query, including when the global profile label has no anchor. -/
theorem actualExplicitCoveredPotentialOwnerReplayJan02(x:Site N.val)
    (hnear:∃s,originalFullSeedOwner851 sites r s=o∧
      ∃y∈sites s,dist (nativeCenteredParent (m:=M.val) L x) y≤
        OriginalShortMandatoryKind851.coverageTest.radius*r):
    actualExplicitOriginalCoveredJan02 P Kall x=
      actualExplicitOriginalCoveredJan02 P (Kall.filter fun k=>kc k=c) x:=by
  obtain ⟨s,hs,y,hy,hd⟩:=hnear
  apply actualExplicitCoveredBoolFiberReplayJan02 P Kall kc support L hsep hK c x
  apply hOwner s hs
  unfold originalFullSeedHalo851
  apply Finset.mem_filter.mpr
  have hn:=mul_le_mul_of_nonneg_right
    (originalShortMandatoryRadius851 OriginalShortMandatoryKind851.coverageTest).2 hr
  exact ⟨Finset.mem_univ _,y,hy,by linarith⟩
end
end Step17Source.Occupied.Marked
