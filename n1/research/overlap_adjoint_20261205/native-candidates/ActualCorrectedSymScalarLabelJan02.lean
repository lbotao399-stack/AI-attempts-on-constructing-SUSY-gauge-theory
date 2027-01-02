import ActualOriginalMeasuredSymmetricReadJan02
import ActualOriginalMaskFrozenScalarLedgerJan02

/-! Exact finite selected root reindex for raw SAME-WAVE scalar log,
with both raw and matched flat read lists. No physical estimate. -/
noncomputable section
namespace Step17Source.Occupied.OriginalCorrectedSymScalarLabelJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open scoped BigOperators

variable {N M:ℕ+}{Read Chart:Type}
variable (A AF:Chart→ActualRootContourPathFamily (SpinCompression N M) Read)
variable (z0:Chart)(agree:Chart→Read→Prop)
variable (H:∀z,ActualRootContourReadAgreement432 (A z0) (A z) (agree z))
variable (HF:∀z,ActualRootContourReadAgreement432 (AF z0) (AF z) (fun _=>True))
variable (pair:∀z i,((A z).bank 0).Path i i≃((AF z).bank 0).Path i i)
variable (hSquare:∀z i p,(HF z).atZero.shape i i (pair z0 i p)=
  pair z i ((H z).atZero.shape i i p))
variable (baseKeep:Finset (ActualPhysicalContourRootKey (A z0)))

def rootEquiv (z:Chart):ActualPhysicalContourRootKey (A z0)≃ActualPhysicalContourRootKey (A z):=
  Equiv.sigmaCongrRight (fun i=>(H z).atZero.shape i i)

/-- Anchor through inverse base-to-base shape (which can be a nontrivial
automorphism) so z0 genuinely retains the original base keep. -/
def actualAnchorKeep:Finset (ActualPhysicalContourRootKey (A z0)):=
  baseKeep.map (rootEquiv A z0 agree H z0).symm.toEmbedding

def selectedRootKeep (z:Chart):Finset (ActualPhysicalContourRootKey (A z)):=
  (actualAnchorKeep A z0 agree H baseKeep).map (rootEquiv A z0 agree H z).toEmbedding

theorem selectedRootKeep_atBase :
    selectedRootKeep A z0 agree H baseKeep z0=baseKeep := by
  classical
  ext p
  simp [selectedRootKeep,actualAnchorKeep]

def selectedAnchorEquiv (z:Chart):
    actualAnchorKeep A z0 agree H baseKeep≃selectedRootKeep A z0 agree H baseKeep z:=by
  classical
  let e:=rootEquiv A z0 agree H z
  exact
    {toFun:=fun p=>⟨e p.val,Finset.mem_map.mpr ⟨p.val,p.property,rfl⟩⟩
     invFun:=fun q=>⟨e.symm q.val,by
       obtain ⟨p,hp,he⟩:=Finset.mem_map.mp q.property
       simpa [←he] using hp⟩
     left_inv:=fun p=>Subtype.ext (e.symm_apply_apply p.val)
     right_inv:=fun p=>Subtype.ext (e.apply_symm_apply p.val)}

def selectedKeepBetween (z:Chart):
    selectedRootKeep A z0 agree H baseKeep z0≃selectedRootKeep A z0 agree H baseKeep z:=
  (selectedAnchorEquiv A z0 agree H baseKeep z0).symm.trans
    (selectedAnchorEquiv A z0 agree H baseKeep z)

theorem selectedKeepWeight (z:Chart)(p:selectedRootKeep A z0 agree H baseKeep z0):
    let q:=selectedKeepBetween A z0 agree H baseKeep z p
    ((A z).bank 0).weight q.val.1 q.val.1 q.val.2=
      ((A z0).bank 0).weight p.val.1 p.val.1 p.val.2:=by
  let q0:actualAnchorKeep A z0 agree H baseKeep:=
    (selectedAnchorEquiv A z0 agree H baseKeep z0).symm p
  have h0:(selectedAnchorEquiv A z0 agree H baseKeep z0) q0=p:=
    (selectedAnchorEquiv A z0 agree H baseKeep z0).apply_symm_apply p
  rw [←h0]
  simpa only [selectedKeepBetween,q0,selectedAnchorEquiv,rootEquiv] using
    ((H z).atZero.sameWeight q0.val.1 q0.val.1 q0.val.2).symm.trans
      ((H z0).atZero.sameWeight q0.val.1 q0.val.1 q0.val.2)

variable (L:ℕ)(cutC:Paper.Lattice M)(lo hi:ℝ)
local notation "Log" z=>actualPhysicalContourScalarFiniteBank (A z) (AF z) (pair z) L cutC lo hi
  (selectedRootKeep A z0 agree H baseKeep z)

def selectedLogShape (z:Chart)(i j:Slot M):(Log z0).Path i j≃(Log z).Path i j:=by
  let e:=selectedKeepBetween A z0 agree H baseKeep z
  have hroot:∀p:selectedRootKeep A z0 agree H baseKeep z0,(e p).val.1=p.val.1:=by
    intro p
    rfl
  exact e.subtypeEquiv (fun p=>by rw [hroot])

theorem selectedLogWeight (z:Chart)(i j:Slot M)(p:(Log z0).Path i j):
    (Log z).weight i j (selectedLogShape A AF z0 agree H pair baseKeep L cutC lo hi z i j p)=
      (Log z0).weight i j p := by
  exact selectedKeepWeight A z0 agree H baseKeep z p.val

/-- Original scalar log read record carries both actual raw and flat
root reads. The comparison square and actual flat read identity pay
the latter, not a whole-path coefficient equality. -/
def selectedLogReads (z:Chart)(i j:Slot M)(p:(Log z).Path i j):List Read:=
  ((A z).bank 0).reads p.val.val.1 p.val.val.1 p.val.val.2 ++
    ((AF z).bank 0).reads p.val.val.1 p.val.val.1 (pair z p.val.val.1 p.val.val.2)

theorem selectedLogReadFromAnchor (z:Chart)
    (p:actualAnchorKeep A z0 agree H baseKeep):
    let q:=selectedAnchorEquiv A z0 agree H baseKeep z p
    ((A z).bank 0).reads q.val.1 q.val.1 q.val.2 ++
      ((AF z).bank 0).reads q.val.1 q.val.1 (pair z q.val.1 q.val.2)=
      ((A z0).bank 0).reads p.val.1 p.val.1 p.val.2 ++
      ((AF z0).bank 0).reads p.val.1 p.val.1 (pair z0 p.val.1 p.val.2) := by
  dsimp [selectedAnchorEquiv, rootEquiv]
  rw [←hSquare z p.val.1 p.val.2]
  rw [←(H z).atZero.sameReads p.val.1 p.val.1 p.val.2,
    ←(HF z).atZero.sameReads p.val.1 p.val.1 (pair z0 p.val.1 p.val.2)]

theorem selectedLogReads_eq (z:Chart)(i j:Slot M)(p:(Log z0).Path i j):
    selectedLogReads A AF z0 agree H pair baseKeep L cutC lo hi z i j
      (selectedLogShape A AF z0 agree H pair baseKeep L cutC lo hi z i j p)=
      selectedLogReads A AF z0 agree H pair baseKeep L cutC lo hi z0 i j p := by
  let q0:actualAnchorKeep A z0 agree H baseKeep:=
    (selectedAnchorEquiv A z0 agree H baseKeep z0).symm p.val
  have h0:(selectedAnchorEquiv A z0 agree H baseKeep z0) q0=p.val:=
    (selectedAnchorEquiv A z0 agree H baseKeep z0).apply_symm_apply p.val
  have hh:=(selectedLogReadFromAnchor A AF z0 agree H HF pair hSquare baseKeep z q0).trans
    (selectedLogReadFromAnchor A AF z0 agree H HF pair hSquare baseKeep z0 q0).symm
  -- The physical root read is projection through the selected anchor,
  -- so the subtype proof of output anchor is irrelevant.
  simpa [selectedLogReads,selectedLogShape,selectedKeepBetween,q0,h0] using hh

end Step17Source.Occupied.OriginalCorrectedSymScalarLabelJan02
end
