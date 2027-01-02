import ActualIntrinsicLocalSeedCompletionJan02
import OriginalActualGeneratedAffineMask851
import ActualCorrectedOwnerBoundaryReplayJan02

/-! Exact all-Config local mask replay on the actual fixed
potential raw seed universe. Regenerate literal original
frozen/active/selected-row predicates from their complete
positive/negative possible seed membership query. Outside
selected labels may differ arbitrarily. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualGeneratedAffineMask851
open XuGap.ActualCorrectedOwnerBoundaryReplayJan02
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {S Row:Type}[Fintype S][DecidableEq S]
variable (sites:S→Finset (NativeSite m))(L:ℕ)(r:ℝ)
variable (tree:Link n→Bool)

/-- EXACT potential seed membership query of the original
actualFrozenLink: both physical centered endpoints and
closed 10r distance. This includes all absent labels. -/
def actualIntrinsicFrozenSeedQueryJan02(e:Link n):Finset S:=by
  classical
  exact Finset.univ.filter (fun s=>∃y∈sites s,
    dist (nativeCenteredParent (m:=m) L e.1) y≤10*r ∨
    dist (nativeCenteredParent (m:=m) L (advance e.1 e.2)) y≤10*r)

variable (A B:Finset S)
theorem actualIntrinsicFrozenSeedQueryReplayJan02(e:Link n)
    (h:∀s∈actualIntrinsicFrozenSeedQueryJan02 sites L r e,s∈A↔s∈B):
    actualFrozenLink (fun s:↥A=>sites s.val) L r tree e=
      actualFrozenLink (fun s:↥B=>sites s.val) L r tree e:=by
  classical
  unfold actualFrozenLink
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨ht,s,y,hy,hd⟩
    have hs:s.val∈actualIntrinsicFrozenSeedQueryJan02 sites L r e:=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,hd⟩
    exact ⟨ht,⟨s.val,(h s.val hs).mp s.property⟩,y,hy,hd⟩
  · rintro ⟨ht,s,y,hy,hd⟩
    have hs:s.val∈actualIntrinsicFrozenSeedQueryJan02 sites L r e:=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,hd⟩
    exact ⟨ht,⟨s.val,(h s.val hs).mpr s.property⟩,y,hy,hd⟩

theorem actualIntrinsicActiveSeedQueryReplayJan02(e:Link n)
    (h:∀s∈actualIntrinsicFrozenSeedQueryJan02 sites L r e,s∈A↔s∈B):
    actualActiveLink (fun s:↥A=>sites s.val) L r tree e=
      actualActiveLink (fun s:↥B=>sites s.val) L r tree e:=by
  unfold actualActiveLink
  rw [actualIntrinsicFrozenSeedQueryReplayJan02 sites L r tree A B e h]

variable (potential:Row→Finset (Link n))
def actualIntrinsicSelectedRowSeedQueryJan02(p:Row):Finset S:=
  (potential p).biUnion (actualIntrinsicFrozenSeedQueryJan02 sites L r)

theorem actualIntrinsicSelectedRowQueryReplayJan02(p:Row)
    (h:∀s∈actualIntrinsicSelectedRowSeedQueryJan02 sites L r potential p,s∈A↔s∈B):
    actualGeneratedSelectedRow (fun s:↥A=>sites s.val) L r tree potential p=
      actualGeneratedSelectedRow (fun s:↥B=>sites s.val) L r tree potential p:=by
  classical
  unfold actualGeneratedSelectedRow
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have he:∀e∈potential p,
      actualActiveLink (fun s:↥A=>sites s.val) L r tree e=
        actualActiveLink (fun s:↥B=>sites s.val) L r tree e:=by
    intro e he
    apply actualIntrinsicActiveSeedQueryReplayJan02
    intro s hs
    exact h s (Finset.mem_biUnion.mpr ⟨e,he,hs⟩)
  constructor
  · rintro ⟨e,hm,hp⟩
    exact ⟨e,hm,(he e hm) ▸ hp⟩
  · rintro ⟨e,hm,hp⟩
    exact ⟨e,hm,(he e hm).symm ▸ hp⟩

/-- For the fixed intrinsic local query, a changed held
completion has identical canonical-seed membership on
all true queried raw labels once its original Bad(Y)
restriction is shared. This derives mask equality only
on actual retained links/rows, not globally. -/
section Canonical
variable {F Noise Site:Type}[DecidableEq F][DecidableEq Noise][DecidableEq Site]
variable (q:ActualIntrinsicSeedBitQueryJan02 (F:=F)(B:=Noise)(Site:=Site))
variable (Bad Bad':Finset Site)
theorem actualIntrinsicCanonicalSeedQueryReplayJan02
    (h:actualIntrinsicBadPresenceJan02 q Bad)
    (h':actualIntrinsicBadPresenceJan02 q Bad')
    (s:F⊕(Noise⊕Site))(hs:s∈actualIntrinsicSeedReadJan02 q):
    s∈actualIntrinsicSeedCompletionJan02 q Bad↔
      s∈actualIntrinsicSeedCompletionJan02 q Bad':=
  (actualIntrinsicSeedBitCompletionJan02 q Bad h s hs).trans
    (actualIntrinsicSeedBitCompletionJan02 q Bad' h' s hs).symm
end Canonical
end
end Step17Source.Occupied.Marked
