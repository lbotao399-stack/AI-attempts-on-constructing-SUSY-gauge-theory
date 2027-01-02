import B7ActualOldRatioNestedGramRead432

/-! Exact same physical structural Gram-neighbor roster across
different selected primary seed types. Require local incident
possible row selection and its entire active potential, not
all global rows nor equality inferred from numerical zeros.
This gives the genuine single additional layer of the
original ratio complete read package. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{I Seed Seed':Type}[Fintype I][Nonempty I][DecidableEq I]
  [Fintype Seed][Fintype Seed']
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V V':Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V')
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(sites':Seed'→Finset (NativeSite M.val))
variable (r:ℝ)(tree tree':Link N.val→Bool)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "P" a=>actualOldAffineActivePotential432 T R sites r tree a
local notation "P'" a=>actualOldAffineActivePotential432 T' R sites' r tree' a
local notation "sel" a=>actualOldAffineRowSelected432 T R sites r tree a
local notation "sel'" a=>actualOldAffineRowSelected432 T' R sites' r tree' a
local notation "N0" q=>actualOldAffineGramNeighborRoster432 T R sites r tree q
local notation "N1" q=>actualOldAffineGramNeighborRoster432 T' R sites' r tree' q

theorem actualCrossPrimaryGramNeighborRosterJan02(q:Col)
    (hsel:∀a:Row,(sel a=true∧q∈P a)↔(sel' a=true∧q∈P' a))
    (hP:∀a:Row,sel a=true∧q∈P a→P a=P' a):
    N0 q=N1 q:=by
  classical
  ext k
  simp only [actualOldAffineGramNeighborRoster432,Finset.mem_insert,Finset.mem_biUnion,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (rfl|⟨a,ha,hk⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a,(hsel a).mp ha,hP a ha ▸ hk⟩
  · rintro (rfl|⟨a,ha,hk⟩)
    · exact Or.inl rfl
    · have ha0:sel a=true∧q∈P a:=(hsel a).mpr ha
      exact Or.inr ⟨a,ha0,(hP a ha0).symm ▸ hk⟩

end
end Step17Source.Occupied.Marked
