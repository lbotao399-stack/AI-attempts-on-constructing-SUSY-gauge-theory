import B7ActualOldOccupiedPostGeometricReadRegister432
import B7ActualOldAffineCurrentWindowPhysicalRead432

/-! Actual occupied post physical path closure through the
literal same selected own-window mean/covariance source.
Raw inputs and explicit physical profile fine a require
all active colors. Pure window column suppliers never
add Gaussian z coordinates. Actual copied/frozen/held
window row reads enter before graph. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualGeneratedSeedGeometry851 ActualGeneratedAffineMask851
  ActualRepairReferenceCell851 ActualOrdinaryProjectedComponentWindow851
  ActualSelectedGramWindowBinding851 ActualNativeSignedRootedPredictor851
noncomputable section
variable {N M:ℕ+}{Seed Key I J:Type}
  [Fintype Seed][DecidableEq Key][Fintype I][DecidableEq I][Nonempty I]
  [Fintype J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(cut:ℕ)(sites:Seed→Finset (NativeSite M.val))
  (r:ℝ)(tree:Link N.val→Bool)(tc rsel:ℝ)
variable (w:Windows J (Link N.val×Fin 3))
variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (forest:ActualAuxiliaryForestPaths N.val)
variable (xiF:Link N.val→Finset (NativeSite N.val))
variable (xiC:Link M.val→Finset (NativeSite M.val))
variable (reg:Key→ActualOldOccupiedPostPathRegister432 N M)
variable (base:Key→ActualOrdinaryDecoratedRead N.val M.val)
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val J
local notation "Fraw" k=>actualOldOccupiedPostRawComplete432 RF forest reg k

/-- Exact active coordinates consumed by physical raw profile
arguments; tree/frozen inputs get no invented z. Every actual
matrix-only supplier stays a separate read, not new Used. -/
def actualOldOccupiedPostUsed432(k:Key):Finset J:=
  actualOldCurrentPhysicalCoordinateUsed432 w (Fraw k)

def actualOldOccupiedPostWindowPacket432(k:Key):Packet:=
  let U:=actualOldOccupiedPostUsed432 w RF forest reg k
  let cols:=U.image w.loc
  cols.toList.foldl (fun acc q=>actualOldCurrentReadPacketUnion432 acc
    (actualOldAffineColumnFullCurrent432 T cutC cut sites r tree tc rsel w q))
      ({raw:=Fraw k,z:=U,columns:=cols}:Packet)

/-- The actual window suppliers do not change the explicit z
roster. A fixed raw input already gets its original coordinates
through Sraw; a matrix supplier remains purely structural. -/
theorem actualOldOccupiedPostWindowPacket_z432(k:Key):
    (actualOldOccupiedPostWindowPacket432 T cutC cut sites r tree tc rsel w RF forest reg k).z=
      actualOldOccupiedPostUsed432 w RF forest reg k:=by
  unfold actualOldOccupiedPostWindowPacket432
  have hf:∀(qs:List (Link N.val×Fin 3))(P:Packet),
      (qs.foldl (fun acc q=>actualOldCurrentReadPacketUnion432 acc
        (actualOldAffineColumnFullCurrent432 T cutC cut sites r tree tc rsel w q)) P).z=P.z:=by
    intro qs
    induction qs with
    | nil=>intro P; rfl
    | cons q qs ih=>
      intro P
      rw [List.foldl_cons,ih]
      simp [actualOldCurrentReadPacketUnion432,actualOldAffineColumnFullCurrent_noZ432]
  exact hf _ _

/-- Complete physical raw and held dependencies including
raw unit Scl and genuine axial routes, then exact own-window
source raw/frozen and held/copied fields. No extra numerical
factor or new repair assignment for copied V inputs. -/
def actualOldOccupiedPostWindowBase432(k:Key):ActualOrdinaryDecoratedRead N.val M.val:=
  let D:=base k
  let P:=actualOldOccupiedPostWindowPacket432 T cutC cut sites r tree tc rsel w RF forest reg k
  {D with
   base:=D.base∪actualOldPhysicalLinkEndpoints432 P.raw
   windowReads:=D.windowReads∪P.columns.image (fun q=>q.1.1)
   outputSupport:=D.outputSupport∪
     (actualOldPhysicalLinkEndpoints432 P.held).image toNativeSite}

local notation "Bwin"=>actualOldOccupiedPostWindowBase432 T cutC cut sites r tree tc rsel w RF forest reg base

/-- Use the SAME complete pregraph window-augmented base for
both original nested remote decision and read attachment.
No remote classification inferred from a narrower numerical
hull before the required complete projected stencil. -/
def actualOldOccupiedPostFullWindowGeometry432(k:Key):ActualOldOccupiedPostPhysicalGeometry432 N M:=
  actualOldOccupiedPostPhysicalGeometryFromRegister432 step.L RF RC forest xiF xiC reg Bwin sites r tree k

def actualOldOccupiedPostFullWindowDecorated432(k:Key):ActualOrdinaryDecoratedRead N.val M.val:=
  actualOldOccupiedPostDecorated432 step.L RF RC forest xiF xiC reg Bwin r tree k

end
end Step17Source.Occupied.Marked
