import ActualOldSignedPhysicalMidpointWindowCovariance432
import OriginalActualGeneratedAffineMask851

/-! True original active/frozen mask signed covariance. Both actual
endpoints are used; negative orientation exchanges them. The
physical seed data are transformed by their exact seed equiv and
full incident sets, and the tree Boolean is the transported
same chosen forest. No new geometry/numerical choice. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeOwnerFineCount851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualFirstSignedChannel432

theorem actualOldSignedNativeStoredEndpoints432(cut:Paper.Lattice N)(h:H)(e:Link N.val):
    let p:=actualOldOrdinarySignedNativeStored432 cut h e
    ({p.1,advance p.1 p.2}:Finset (Site N.val))=
      {actualOldSignedNativeOrientedStart432 cut h e.1,
       actualOldSignedNativeOrientedStart432 cut h (advance e.1 e.2)}:=by
  classical
  dsimp only
  rw [actualOldNativeSignedStoredStartRetreat432,actualOldSignedNativeStoredAxis432,
    actualOldNativeSignedOrientedAdvance432]
  by_cases he:h.2 e.2 <;> simp [he,advance_retreat,Finset.insert_comm]

theorem actualOldSignedParentEndpointSet432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (hodd:2*((L-1)/2)=L-1)(cut:Paper.Lattice N)(h:H)(e:Link N.val):
    let p:=actualOldOrdinarySignedNativeStored432 cut h e
    ({nativeCenteredParent (m:=M.val) L p.1,
      nativeCenteredParent (m:=M.val) L (advance p.1 p.2)}:Finset (NativeSite M.val))=
     {actualOldNativeSignedCoord432 h (nativeCenteredParent (m:=M.val) L e.1),
      actualOldNativeSignedCoord432 h (nativeCenteredParent (m:=M.val) L (advance e.1 e.2))}:=by
  classical
  dsimp only
  have hh:=congrArg (Finset.image (nativeCenteredParent (m:=M.val) L))
    (actualOldSignedNativeStoredEndpoints432 cut h e)
  simpa [actualOldSignedNativeCenteredParent432 L hL hNM hodd] using hh

variable {Seed Seed':Type}
variable (sites:Seed→Finset (NativeSite M.val))(sites':Seed'→Finset (NativeSite M.val))
variable (es:Seed'≃Seed)
variable (L:ℕ)(r:ℝ)(tree tree':Link N.val→Bool)
variable (cut:Paper.Lattice N)(h:H)
variable (hL:0<L)(hNM:N.val=L*M.val)(hodd:2*((L-1)/2)=L-1)
variable (hSites:∀s:Seed',sites (es s)=
  (sites' s).image (actualOldNativeSignedCoord432 h))
variable (hTree:∀e,tree' e=tree (actualOldOrdinarySignedNativeStored432 cut h e))

/-- Actual original frozen condition uses the whole endpoint
set and all selected seed incident sites. It is invariant
under exact simultaneous physical pull (including reversed
stored endpoint order). -/
theorem actualOldSignedFrozenMask432(e:Link N.val):
    actualFrozenLink sites' L r tree' e=
      actualFrozenLink sites L r tree (actualOldOrdinarySignedNativeStored432 cut h e):=by
  classical
  let p:=actualOldOrdinarySignedNativeStored432 cut h e
  let g:=actualOldNativeSignedCoord432 h (m:=M.val)
  have hd:∀x y:NativeSite M.val,dist (g x) (g y)=dist x y:=by
    intro x y
    exact_mod_cast actualOldSignedNativeDistEq432 h x y
  have he:=actualOldSignedParentEndpointSet432 L hL hNM hodd cut h e
  unfold actualFrozenLink
  apply congrArg decide
  rw [hTree]
  apply propext
  refine and_congr_right fun _=>?_
  constructor
  · rintro ⟨s,y,hy,hyD⟩
    refine ⟨es s,g y,by rw [hSites];exact Finset.mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
    rcases hyD with h0|h1
    · have hm:g (nativeCenteredParent (m:=M.val) L e.1)∈
        ({nativeCenteredParent (m:=M.val) L p.1,
          nativeCenteredParent (m:=M.val) L (advance p.1 p.2)}:Finset (NativeSite M.val)):=by
        rw [he];simp
      rcases Finset.mem_insert.mp hm with hm|hm
      · left;rw [←hm,hd];exact h0
      · right;rw [←Finset.mem_singleton.mp hm,hd];exact h0
    · have hm:g (nativeCenteredParent (m:=M.val) L (advance e.1 e.2))∈
        ({nativeCenteredParent (m:=M.val) L p.1,
          nativeCenteredParent (m:=M.val) L (advance p.1 p.2)}:Finset (NativeSite M.val)):=by
        rw [he];simp
      rcases Finset.mem_insert.mp hm with hm|hm
      · left;rw [←hm,hd];exact h1
      · right;rw [←Finset.mem_singleton.mp hm,hd];exact h1
  · rintro ⟨s,y,hy,hyD⟩
    obtain ⟨s',rfl⟩:=es.surjective s
    rw [hSites] at hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    refine ⟨s',z,hz,?_⟩
    rcases hyD with h0|h1
    · have hm:nativeCenteredParent (m:=M.val) L p.1∈
        ({g (nativeCenteredParent (m:=M.val) L e.1),
          g (nativeCenteredParent (m:=M.val) L (advance e.1 e.2))}:Finset (NativeSite M.val)):=by
        rw [←he];simp
      rcases Finset.mem_insert.mp hm with hm|hm
      · left;rw [hm,hd] at h0;exact h0
      · right;rw [Finset.mem_singleton.mp hm,hd] at h0;exact h0
    · have hm:nativeCenteredParent (m:=M.val) L (advance p.1 p.2)∈
        ({g (nativeCenteredParent (m:=M.val) L e.1),
          g (nativeCenteredParent (m:=M.val) L (advance e.1 e.2))}:Finset (NativeSite M.val)):=by
        rw [←he];simp
      rcases Finset.mem_insert.mp hm with hm|hm
      · left;rw [hm,hd] at h1;exact h1
      · right;rw [Finset.mem_singleton.mp hm,hd] at h1;exact h1

theorem actualOldSignedActiveMask432(e:Link N.val):
    actualActiveLink sites' L r tree' e=
      actualActiveLink sites L r tree (actualOldOrdinarySignedNativeStored432 cut h e):=by
  unfold actualActiveLink
  rw [hTree,actualOldSignedFrozenMask432 sites sites' es L r tree tree' cut h hL hNM hodd hSites hTree]

end
end Step17Source.Occupied.Marked