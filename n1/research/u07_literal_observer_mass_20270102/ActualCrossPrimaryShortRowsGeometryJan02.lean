import ActualCorrectedShortAffineTouchingRowsJan02

/-! Actual local short analytic row roster equality across
different full active location sets. The true original direct
physical rows + queried fine vectors determine requested
columns; own windows determined by actual physical location,
then true selected touching rows once. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I J J' Seed Seed':Type*}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][DecidableEq J][Fintype J'][DecidableEq J']
  [Fintype Seed][Fintype Seed']
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>Link N.val×Fin 3
local notation "RR"=>ActualOldAllChannelInputRow432 N M
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V V':Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V')
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(sites':Seed'→Finset (NativeSite M.val))
variable (r:ℝ)(tree tree':Link N.val→Bool)
variable (w:Windows J Col)(w':Windows J' Col)
variable (direct:Finset RR)(fineArgs:Finset (Link N.val))
local notation "Q0"=>actualCorrectedShortRequestedColumnsJan02 T R sites r tree direct fineArgs
local notation "Q1"=>actualCorrectedShortRequestedColumnsJan02 T' R sites' r tree' direct fineArgs
local notation "P0"=>actualCorrectedShortOwnWindowColumnsJan02 w Q0
local notation "P1"=>actualCorrectedShortOwnWindowColumnsJan02 w' Q1

theorem actualCrossShortRequestedColumnsJan02
    (h:∀a∈direct,actualOldAffineActivePotential432 T R sites r tree a=
      actualOldAffineActivePotential432 T' R sites' r tree' a):Q0=Q1:=by
  unfold actualCorrectedShortRequestedColumnsJan02
  congr 1
  apply Finset.biUnion_congr rfl
  exact h

/-- Compare exactly windows of the actually requested active
locations only. The outside active set need not agree. -/
theorem actualCrossShortOwnWindowColumnsJan02
    (hQ:Q0=Q1)
    (hactive:∀q∈Q0,(∃i,w.loc i=q)↔(∃j,w'.loc j=q))
    (hpatch:∀i j,w.loc i∈Q0→w.loc i=w'.loc j→w.patch i=w'.patch j):
    P0=P1:=by
  classical
  ext p
  simp only [actualCorrectedShortOwnWindowColumnsJan02,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,hp⟩
    obtain ⟨j,hj⟩:=(hactive (w.loc i) hi).mp ⟨i,rfl⟩
    exact ⟨j,hQ ▸ (hj.symm ▸ hi),hpatch i j hi hj.symm ▸ hp⟩
  · rintro ⟨j,hj,hp⟩
    have hj0:w'.loc j∈Q0:=hQ.symm ▸ hj
    obtain ⟨i,hi⟩:=(hactive (w'.loc j) hj0).mpr ⟨j,rfl⟩
    have hi0:w.loc i∈Q0:=hi.symm ▸ hj0
    exact ⟨i,hi0,(hpatch i j hi0 hi).symm ▸ hp⟩

/-- Original local touching set is precisely the selected
possible rows incident to the common patch union plus the
direct original rows. Equality is from its genuine local
physical predicate, not arbitrary complete global L. -/
theorem actualCrossShortTouchingRowsJan02
    (hP:P0=P1)
    (hsel:∀a:RR,
       (actualOldAffineRowSelected432 T R sites r tree a=true∧
         ∃q∈P0,q.1∈actualOldAffinePotentialPhysical432 T R a)↔
       (actualOldAffineRowSelected432 T' R sites' r tree' a=true∧
         ∃q∈P1,q.1∈actualOldAffinePotentialPhysical432 T' R a)):
    actualCorrectedShortLocalAffineRowsJan02 T R sites r tree w direct fineArgs=
      actualCorrectedShortLocalAffineRowsJan02 T' R sites' r tree' w' direct fineArgs:=by
  classical
  ext a
  simp only [actualCorrectedShortLocalAffineRowsJan02,Finset.mem_union,Finset.mem_filter,
    Finset.mem_univ,true_and]
  exact or_congr Iff.rfl (hsel a)

end
end Step17Source.Occupied.Marked
