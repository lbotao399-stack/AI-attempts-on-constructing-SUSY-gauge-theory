import ActualOldStartupMarkedEKOwner432
import OriginalActualRepairComponentField851

/-! Exact equality of original true Startup flag groups and
the native restored graph after adding the whole existing
flag-touched collar occurrences. Each added support is inside
its touched actual flag halo, so no new connected group arises.
Proof uses actual physical corner geometry and literal
mixedPackingGraph overlap, not an abstract assumed owner. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFlaggedCorrectionOwner851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualRepairMarkComponents851
open XuGap
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldPlaquetteCornerDistance432(p:OldPlaquetteIndex n)(y:ActualFiniteSU2OverlapU01.Site n)
    (hy:y∈actualOldPlaquetteCorners432 p):
    nativeSupDist (toNativeSite p.1) (toNativeSite y)≤2:=by
  simp only [actualOldPlaquetteCorners432,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl|rfl
  · rw [nativeSupSelf];omega
  · exact (storedStepDist p.1 p.2.1).trans (by omega)
  · exact (storedStepDist p.1 p.2.2).trans (by omega)
  · exact twoStepDist p.1 p.2.1 p.2.2

/-- Conservative radius 4 suffices by the already actual native
two-step source (original Cb much larger). The stronger true
sup radius1 is not needed in this owner identification. -/
theorem actualOldStartupHaloContainsIncident432(t:ℝ)(U:Config n)(r:ℕ)(hr:4≤r)
    (p:OldPlaquetteIndex n)(f:{x:ActualFiniteSU2OverlapU01.Site n // x∈actualOldStartupFlags432 t U})
    (hf:f.val∈actualOldPlaquetteCorners432 p):
    actualOldPlaquetteCorners432 p⊆(actualOldStartupFlagGeometry432 t U r).halo f:=by
  intro y hy
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have h1:=actualOldPlaquetteCornerDistance432 p f.val hf
  have h2:=actualOldPlaquetteCornerDistance432 p y hy
  have h3:=nativeSupTriangle (toNativeSite f.val) (toNativeSite p.1) (toNativeSite y)
  rw [nativeSupSymm (toNativeSite f.val) (toNativeSite p.1)] at h3
  omega

variable (D:ActualOldStartupFlagGeometry432 (n:=n))
abbrev OldOriginalFlag432:={x:ActualFiniteSU2OverlapU01.Site n // x∈D.flags}
abbrev OldOriginalOwner432:=(mixedPackingGraph944 D.halo).ConnectedComponent
abbrev OldRestoredOccurrence432:=Occurrence D.halo actualOldPlaquetteCorners432 D.mult

def actualOldOriginalOwner432(f:OldOriginalFlag432 D):OldOriginalOwner432 D:=
  (mixedPackingGraph944 D.halo).connectedComponentMk f

theorem actualOldCorrectionTouched432(c:D.Correction432):
    actualOldStartupTouched432 D.flags c.1:=by
  by_contra h
  have hlt:=c.2.isLt
  simp [omittedMultiplicity,ActualOldStartupFlagGeometry432.mult,h] at hlt

theorem actualOldCorrectionTouchedFlag432(c:D.Correction432):
    ∃f:OldOriginalFlag432 D,f.val∈actualOldPlaquetteCorners432 c.1:=by
  obtain ⟨x,hx⟩:=Finset.not_disjoint_iff_nonempty_inter.mp
    (actualOldCorrectionTouched432 D c).2
  obtain ⟨hf,hp⟩:=Finset.mem_inter.mp hx
  exact ⟨⟨x,hf⟩,hp⟩

def actualOldRestoredFlagAnchor432:
    OldRestoredOccurrence432 D→OldOriginalFlag432 D
  | .inl f=>f
  | .inr c=>Classical.choose (actualOldCorrectionTouchedFlag432 D c)

theorem actualOldRestoredSupportContained432
    (hGeometry:∀(p:OldPlaquetteIndex n)(f:OldOriginalFlag432 D),
      f.val∈actualOldPlaquetteCorners432 p→actualOldPlaquetteCorners432 p⊆D.halo f)
    (o:OldRestoredOccurrence432 D):
    occurrenceSupport D.halo actualOldPlaquetteCorners432 D.mult o⊆
      D.halo (actualOldRestoredFlagAnchor432 D o):=by
  cases o with
  | inl f=>exact le_rfl
  | inr c=>exact hGeometry c.1 _ (Classical.choose_spec (actualOldCorrectionTouchedFlag432 D c))

theorem actualOldOriginalOwnerOverlap432(f v:OldOriginalFlag432 D)
    (h:¬Disjoint (D.halo f) (D.halo v)):
    actualOldOriginalOwner432 D f=actualOldOriginalOwner432 D v:=by
  by_cases he:f=v
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.eq.mpr
      (show (mixedPackingGraph944 D.halo).Adj f v from ⟨he,h⟩).reachable

theorem actualOldOriginalOwnerFromRestored432
    (hGeometry:∀(p:OldPlaquetteIndex n)(f:OldOriginalFlag432 D),
      f.val∈actualOldPlaquetteCorners432 p→actualOldPlaquetteCorners432 p⊆D.halo f)
    (o o':OldRestoredOccurrence432 D)
    (h:restoredOwner D.halo actualOldPlaquetteCorners432 D.mult o=
      restoredOwner D.halo actualOldPlaquetteCorners432 D.mult o'):
    actualOldOriginalOwner432 D (actualOldRestoredFlagAnchor432 D o)=
      actualOldOriginalOwner432 D (actualOldRestoredFlagAnchor432 D o'):=by
  have hreach: (mixedPackingGraph944 (occurrenceSupport D.halo
      actualOldPlaquetteCorners432 D.mult)).Reachable o o':=
    SimpleGraph.ConnectedComponent.eq.mp h
  obtain ⟨w⟩:=hreach
  induction w with
  | nil=>rfl
  | @cons u v w huv walk ih=>
    apply Eq.trans _ ih
    apply actualOldOriginalOwnerOverlap432 D
    intro hd
    apply huv.2
    rw [Finset.disjoint_left]
    intro y hy hz
    exact (Finset.disjoint_left.mp hd)
      (actualOldRestoredSupportContained432 D hGeometry u hy)
      (actualOldRestoredSupportContained432 D hGeometry v hz)

/-- Exact reverse inclusion (old flag path is a restored flag
path; do not generate new tags or change physical read lists). -/
theorem actualOldRestoredOwnerFromOriginal432
    (f v:OldOriginalFlag432 D)
    (h:actualOldOriginalOwner432 D f=actualOldOriginalOwner432 D v):
    restoredOwner D.halo actualOldPlaquetteCorners432 D.mult (.inl f)=
      restoredOwner D.halo actualOldPlaquetteCorners432 D.mult (.inl v):=by
  have hreach:(mixedPackingGraph944 D.halo).Reachable f v:=
    SimpleGraph.ConnectedComponent.eq.mp h
  obtain ⟨w⟩:=hreach
  induction w with
  | nil=>rfl
  | @cons u v w huv walk ih=>
    exact (restoredOwnerOverlap D.halo actualOldPlaquetteCorners432 D.mult
      (.inl u) (.inl v) huv.2).trans ih

theorem actualOldStartupOwnerSame432(t:ℝ)(U:Config n)(r:ℕ)(hr:4≤r)
    (f v:OldOriginalFlag432 (actualOldStartupFlagGeometry432 t U r)):
    let D:=actualOldStartupFlagGeometry432 t U r
    (restoredOwner D.halo actualOldPlaquetteCorners432 D.mult (.inl f)=
      restoredOwner D.halo actualOldPlaquetteCorners432 D.mult (.inl v)) ↔
      actualOldOriginalOwner432 D f=actualOldOriginalOwner432 D v:=by
  intro D
  constructor
  · intro h
    exact actualOldOriginalOwnerFromRestored432 D
      (actualOldStartupHaloContainsIncident432 t U r hr) (.inl f) (.inl v) h
  · exact actualOldRestoredOwnerFromOriginal432 D f v

end
end XuGap.ActualMicroscopicRowsU01
