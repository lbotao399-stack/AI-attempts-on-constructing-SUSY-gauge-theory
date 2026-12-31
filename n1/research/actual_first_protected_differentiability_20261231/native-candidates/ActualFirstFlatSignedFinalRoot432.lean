import ActualFirstMeasuredFlatDQRootGradient432
import ActualFirstAllChannelMeasuredAffineTable432
import ActualFirstRawHardStationaryTree432
import ActualFirstTreeRootCaseFromCompound432

/-! Exact site-level root-grid covariance for the actual first
hard-two/soft compound final roots. Does NOT assert pointwise
even hard-cell parent covariance off roots. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
variable (N M:ℕ+) (L:ℕ)

def actualFirstScaleMIDLift432 (x:ZMod M.val):ZMod N.val:=
  ((L:ℤ)*(x.val:ℤ):ℤ)

theorem actualFirstScaleMIDLift_int432 (hNM:N.val=L*M.val)(a:ℤ):
    actualFirstScaleMIDLift432 N M L (a:ZMod M.val)=((L:ℤ)*a:ℤ):=by
  unfold actualFirstScaleMIDLift432
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  have h:(M.val:ℤ)∣a-(((a:ZMod M.val).val:ℤ):ℤ):=by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    simp
  obtain ⟨k,hk⟩:=h
  use k
  push_cast at *
  rw [hNM]
  push_cast
  nlinarith only [hk]

theorem actualFirstScaleMIDLift_neg432 (hNM:N.val=L*M.val)(x:ZMod M.val):
    actualFirstScaleMIDLift432 N M L (-x)=-actualFirstScaleMIDLift432 N M L x:=by
  have hx:((x.val:ℤ):ZMod M.val)=x:=by simp
  rw [←hx,←Int.cast_neg,actualFirstScaleMIDLift_int432 N M L hNM,
    actualFirstScaleMIDLift_int432 N M L hNM]
  push_cast
  ring

def actualFirstMIDRootGrid432 (cutN:Paper.Lattice N)(u:Paper.Lattice M):Paper.Lattice N:=
  fun j=>cutN j+1+actualFirstScaleMIDLift432 N M L (u j)

theorem actualFirstNativeRootOnGrid432 (hL:0<L)(hNM:N.val=L*M.val)
    (cutN:Paper.Lattice N)(y:Site M.val):
    siteEquiv N cutN (fineCenter L hL hNM y)=
      actualFirstMIDRootGrid432 N M L cutN (fun j=>(coord y j).val):=by
  funext j
  rw [site_apply,finEquiv_cast,fineCenterCoord]
  simp [actualFirstMIDRootGrid432,actualFirstScaleMIDLift432,
    ZMod.val_natCast,Nat.mod_eq_of_lt (coord y j).isLt]
  push_cast
  ring

/-- Literal true signed MID pivot at cut+1 maps only the actual
root GRID. No assertion of parent equivariance at even boundary
fine sites. -/
theorem actualFirstMIDRootGridSigned432
    (hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(u:Paper.Lattice M):
    actualFirstSignedMidSiteAt432 N h (cutN+1)
      (actualFirstMIDRootGrid432 N M L cutN u)=
      actualFirstMIDRootGrid432 N M L cutN (actualFirstSignedSite432 h u):=by
  funext j
  let i:=h.1.symm j
  cases hs:h.2 i <;>
    simp [actualFirstSignedMidSiteAt432,actualFirstSignedSite432,actualFirstMIDRootGrid432,
      i,hs,actualFirstScaleMIDLift_neg432 N M L hNM] <;> abel

theorem actualFirstRawRootGridRebind432
    (cutN:Paper.Lattice N)(u:Paper.Lattice M):
    Paper.fineSite (actualFirstMIDRootGrid432 N M L cutN u)=
      actualFirstRawHardCoarseRoot432 L cutN u:=by
  unfold actualFirstRawHardCoarseRoot432
  congr 1
  funext j
  simp [actualFirstMIDRootGrid432, actualFirstScaleMIDLift432,
    actualSmoothRoot,actualCenteredFineShift]
  push_cast
  ring

/-- Exact physical all-signed endpoint root image, no new fitted
tree or shifted root coordinate. -/
theorem actualFirstSignedNativeRootOnPhysicalGrid432 (hL:0<L)(hNM:N.val=L*M.val)
    (cutN:Paper.Lattice N)(h:ActualFirstSignedChannel432)(y:Site M.val):
    ∃u:Paper.Lattice M,
      actualFirstSignedFineSiteAt432 N h (cutN+1)
        (Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM y)))=
        actualFirstRawHardCoarseRoot432 L cutN u:=by
  use actualFirstSignedSite432 h (fun j=>(coord y j).val)
  rw [actualFirstSignedFineOddRoot432,actualFirstNativeRootOnGrid432 N M L hL hNM cutN y,
    actualFirstMIDRootGridSigned432 N M L hNM,
    actualFirstRawRootGridRebind432 N M L]

/-- True compound parent of an actual centered native final
root, before any signed site transform. Hard parent cancels the
odd hard map; ordinary native centered parent uses the exact
integer floor and L>0. -/
theorem actualFirstCompoundParentNativeRoot432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)(y:Site M.val):
    compoundNativeParent N M L cutN
      (Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM y)))=
      (fun j=>(coord y j).val:Paper.Lattice M):=by
  rw [compound_parent_at_mid,Equiv.symm_apply_apply]
  funext j
  unfold nativeCenteredParent
  rw [fineCenterCoord]
  have hb:(L-1)/2<L:=by omega
  rw [Nat.mul_comm L (coord y j).val,add_comm,
    Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hb,zero_add]

/-- Each physical grid root is fixed by this actual tree parent
receipt, not merely contained in a candidate set of roots. -/
theorem actualFirstPhysicalGridRootFixed432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (T:ActualStationaryPaperTree (N*2))
    (hTree:ActualFirstHardTreeParentReceipt432 (M:=M) L cutN T)
    (u:Paper.Lattice M):
    T.root (actualFirstRawHardCoarseRoot432 L cutN u)=
      actualFirstRawHardCoarseRoot432 L cutN u:=by
  let y:= (siteEquiv M (fun _=>-1)).symm u
  have hu:(fun j=>(coord y j).val:Paper.Lattice M)=u:=by
    funext j
    have h:=congrFun ((siteEquiv M (fun _=>-1)).apply_symm_apply u) j
    rw [site_apply,finEquiv_cast] at h
    simpa [y] using h
  have hr:Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM y))=
      actualFirstRawHardCoarseRoot432 L cutN u:=by
    rw [actualFirstNativeRootOnGrid432 N M L hL hNM cutN y,hu,
      actualFirstRawRootGridRebind432 N M L]
  rw [hTree,←hr,show actualFirstCenteredCompoundParent432 N M L cutN
      (Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM y)))=u from
      (actualFirstCompoundParentNativeRoot432 N M L hL hNM cutN y).trans hu]
  exact hr.symm

section ActualAllH
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)

/-- Actual all-H measured dQ kills root-zero physical gradients,
with actual flat patch reentry and true root-grid geometry. The
remaining hRooted receipt is the literal measured-normalized
derivative equality to the already actual per-bond rootedBond,
proved by same finite H/G and sample computation. -/
theorem actualFirstAllHMeasuredFlatDqRootZero432
    (tree:ActualStationaryPaperTree (N*2))
    (hTree:ActualFirstHardTreeParentReceipt432 (M:=M) step.L cutN tree)
    (hRooted:∀h b,ActualFirstFlatMeasuredRootedReceipt432 N cutN
      (actualFirstFlatBondRecord432 N (T.data h b)))
    (h:ActualFirstSignedChannel432)(b:RegisteredBond M.val)(c:Fin 3)
    (u:Paper.Lattice (N*2)→Fin 3→ℝ)
    (hu:∀x c,u (tree.root x) c=0):
    (∑ q:FineCol N,actualFirstSignedDQ432 N M (cutN+1)
      (Paper.trivialField (N*2)) (actualFirstMeasuredFlatReferenceDQ432 N M T) h b c q*
        actualFirstPhysicalGradient432 N u q)=0:=by
  let D:=actualFirstFlatBondRecord432 N (T.data h b)
  change (∑ q:FineCol N,actualFirstSignedPhysicalColumn432 N h (cutN+1)
      (Paper.trivialField (N*2))
      (actualFirstReferenceDQValue432 N cutN (Paper.trivialField (N*2)) D c)
      q.1 q.2*actualFirstPhysicalGradient432 N u q)=0
  rw [actualFirstFlatSignedMeasuredDQGradient432 N cutN (cutN+1) h D
    step.hL (by rfl) (by rfl) (hRooted h b) u c]
  have hL:D.rootL=fineCenter step.L step.hL hNM b.1:=T.rootL h b
  have hR:D.rootR=fineCenter step.L step.hL hNM (advance b.1 b.2):=T.rootR h b
  rw [hL,hR]
  rcases actualFirstSignedNativeRootOnPhysicalGrid432 N M step.L step.hL hNM cutN h b.1 with
    ⟨x,hx⟩
  rcases actualFirstSignedNativeRootOnPhysicalGrid432 N M step.L step.hL hNM cutN h
      (advance b.1 b.2) with ⟨y,hy⟩
  rw [hx,hy]
  have hx0:=hu (actualFirstRawHardCoarseRoot432 step.L cutN x) c
  have hy0:=hu (actualFirstRawHardCoarseRoot432 step.L cutN y) c
  rw [actualFirstPhysicalGridRootFixed432 N M step.L step.hL hNM cutN tree hTree] at hx0 hy0
  rw [hx0,hy0,sub_self]

end ActualAllH
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDRootGridSigned432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedNativeRootOnPhysicalGrid432
