import ActualFirstHardCompoundCrossing432
import ActualFirstHeldPhysicalCoordinatesCore432
import OriginalActualReplicaPlaquette851

/-! Source-only literal hard-two composition of original centered copied
field. Both physical flags are tested before modular reduction. This
constructs Ubar before selecting the physical windows; it does not
identify an independently supplied held chart by numerical coincidence. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+} (L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- First raw hard field copies a MID native field on true odd-root
crossings, and is identity on all other stored edges. -/
def actualFirstHardNativeCopy432 (cutF:Paper.Lattice (N*2))
    (cutN:Paper.Lattice N)(V:Config N.val):Config (N*2).val:=
  fun e=>
    let x:=siteEquiv (N*2) cutF e.1
    if actualFirstHardCrosses432 N x e.2 then
      V ((siteEquiv N cutN).symm (hardMidParent N x),e.2)
    else 1

/-- Literal first raw Ubar obtained by first soft centered copy and
then true hard copy. No reference repair or gauge restoration enters. -/
def actualFirstCompoundNativeCopy432 (cutF:Paper.Lattice (N*2))
    (cutN:Paper.Lattice N)(W:Config M.val):Config (N*2).val:=
  actualFirstHardNativeCopy432 cutF cutN (centeredReplica L W)

/-- Actual compound copy internal/crossing formula. The parent is
the literal native coarse site, not an author lattice without cut. -/
theorem actualFirstCompoundNativeCopy_read432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(W:Config M.val)
    (e:Link (N*2).val):
    actualFirstCompoundNativeCopy432 L cutF cutN W e=
      if actualFirstCompoundCrosses432 N L cutN
        (siteEquiv (N*2) cutF e.1) e.2 then
        W (fromNativeSite (compoundNativeParent N M L cutN
          (siteEquiv (N*2) cutF e.1)),e.2)
      else 1:=by
  classical
  unfold actualFirstCompoundNativeCopy432 actualFirstHardNativeCopy432
    actualFirstCompoundCrosses432 centeredReplica physicalParent compoundNativeParent
  dsimp only
  split_ifs <;> simp_all

/-- The copied infinitesimal cochain, in the SAME true native
coarse labels. Group exponential compatibility follows pointwise:
internal exp(0)=1, crossing reads exactly the original W. -/
def actualFirstCompoundCopyLinear432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (B:Link M.val→Fin 3→ℝ):Link (N*2).val→Fin 3→ℝ:=
  fun e c=>
    if actualFirstCompoundCrosses432 N L cutN
      (siteEquiv (N*2) cutF e.1) e.2 then
      B (fromNativeSite (compoundNativeParent N M L cutN
        (siteEquiv (N*2) cutF e.1)),e.2) c
    else 0

theorem actualFirstCompoundCopyExp432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (B:Link M.val→Fin 3→ℝ)(E:(Fin 3→ℝ)→SU2)
    (hE:E 0=1)(e:Link (N*2).val):
    actualFirstCompoundNativeCopy432 L cutF cutN (fun k=>E (B k)) e=
      E (actualFirstCompoundCopyLinear432 L cutF cutN B e):=by
  classical
  rw [actualFirstCompoundNativeCopy_read432]
  unfold actualFirstCompoundCopyLinear432
  by_cases hc:actualFirstCompoundCrosses432 N L cutN (siteEquiv (N*2) cutF e.1) e.2
  · simp [hc]
  · simp [hc,hE]

variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]

/-- The original selected held chart must use this actual copied
field as its Ubar. It may NOT be replaced after rows/windows were
computed. This named receipt is discharged at original physical
chart construction, before any selection; all row/mean laws stay. -/
def ActualFirstHeldCompoundCopyReceipt432
    (A:ActualFirstHeldPhysicalCoordinates N I R)
    (cutN:Paper.Lattice N)(W:Config M.val):Prop:=
  A.Ubar=actualFirstCompoundNativeCopy432 L A.cut cutN W

theorem actualFirstHeldCompoundCopy_read432
    (A:ActualFirstHeldPhysicalCoordinates N I R)
    (cutN:Paper.Lattice N)(W:Config M.val)
    (hCopy:ActualFirstHeldCompoundCopyReceipt432 L A cutN W)
    (e:Link (N*2).val):
    A.Ubar e=
      actualFirstCompoundNativeCopy432 L A.cut cutN W e:=by
  rw [hCopy]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCompoundNativeCopy_read432
#print axioms Step17Source.Occupied.Marked.actualFirstCompoundCopyExp432
