import Step05ActualFirstCompoundCopyPlaquette432
import ActualOccupiedHeldPhysicalRepairPair432

/-! The exact odd-root hard pair of ORIGINAL copied raw field
collapses to its soft centered replica. This binds actual protected
table Ubar on MID to the original copied W, not repaired or raw z0.
Same cut-aware Paper.fermionLinks and multiplication order. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstHardFineRootInternal432 (x:Paper.Lattice N)(j:Fin 4):
    ¬actualFirstHardCrosses432 N (Paper.fineSite x) j:=by
  unfold actualFirstHardCrosses432
  rw [fineSite_val]
  have hp:=N.pos
  omega

theorem actualFirstHardFineRootSecondCross432 (x:Paper.Lattice N)(j:Fin 4):
    actualFirstHardCrosses432 N (Paper.fineSite x+Paper.unitStep j) j:=by
  unfold actualFirstHardCrosses432
  simp only [Pi.add_apply,Paper.unitStep,Pi.single_eq_same]
  have h1:1<(N*2).val:=by change 1<N.val*2; have hp:=N.pos; omega
  rw [ZMod.val_add,show (1:ZMod (N*2).val).val=1 from ZMod.val_natCast_of_lt h1,
    fineSite_val,show (N*2).val=2*N.val from by change N.val*2=2*N.val;omega]
  have hp:=N.pos
  have hx:=(x j).val_lt
  omega

theorem actualFirstHardFineRootSecondParent432 (x:Paper.Lattice N)(j:Fin 4):
    hardMidParent N (Paper.fineSite x+Paper.unitStep j)=x:=by
  rw [actualFirstHardMidParentStep432,if_neg (actualFirstHardFineRootInternal432 x j),
    hardMidParent_fineSite]

/-- Native physical MID stored link from the exact two raw halves
of the copied field. Hard odd first is identity, even second reads
the actual same MID stored q, including at seam. -/
theorem actualFirstHardCopyFermionMID432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (V:Config N.val):
    sourceConfig N cutN
      (Paper.fermionLinks (actualNativeFieldToPaper (N*2) cutF
        (actualFirstHardNativeCopy432 cutF cutN V)))=V:=by
  classical
  funext e
  let x:=siteEquiv N cutN e.1
  change sourceLink
    (HeldHaar.ownerLink (actualFirstHardNativeCopy432 cutF cutN V
      ((siteEquiv (N*2) cutF).symm (Paper.fineSite x),e.2)) *
     HeldHaar.ownerLink (actualFirstHardNativeCopy432 cutF cutN V
      ((siteEquiv (N*2) cutF).symm (Paper.fineSite x+Paper.unitStep e.2),e.2)))=V e
  unfold actualFirstHardNativeCopy432
  simp only [Equiv.apply_symm_apply,if_neg (actualFirstHardFineRootInternal432 x e.2),
    if_pos (actualFirstHardFineRootSecondCross432 x e.2),
    actualFirstHardFineRootSecondParent432,x,Equiv.symm_apply_apply]
  change HeldHaar.ownerSourceMulEquiv
    (HeldHaar.ownerSourceMulEquiv.symm (1:SU2)*HeldHaar.ownerSourceMulEquiv.symm (V e))=V e
  simp

theorem actualFirstCompoundCopyFermionMID432
    (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(W:Config M.val):
    sourceConfig N cutN
      (Paper.fermionLinks (actualNativeFieldToPaper (N*2) cutF
        (actualFirstCompoundNativeCopy432 L cutF cutN W)))=centeredReplica L W:=
  actualFirstHardCopyFermionMID432 cutF cutN (centeredReplica L W)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCompoundCopyFermionMID432
