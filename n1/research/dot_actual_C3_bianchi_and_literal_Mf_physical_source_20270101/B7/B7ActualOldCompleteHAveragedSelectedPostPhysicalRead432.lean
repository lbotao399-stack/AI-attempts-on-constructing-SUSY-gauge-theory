import B7ActualOldCompleteHAveragedPostReadReentry432

/-! Bind the actual new selected complete H-averaged post
key orbit decoder to the physical full orbit dependency
registry. This source is before gas graph and Used. Both
G/S channel functions must be the genuine same Q produced
by actualOldOccupiedCompleteProtectedGraph/ScalarChannel,
not arbitrary independent curves. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable {M:ℕ+}{Read Chart Orbit:Type}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>XuGap.ActualFiniteSU2OverlapU01.Slot M.val
local notation "PS"=>Paper.ActualAuthorGeneratedExteriorRead432.Slot M
local notation "H"=>ActualStationaryHChannel
variable (G:Chart→H→ℂ→ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (S:Chart→H→ℂ→PathMatrix PS PS)
variable (z0:Chart)(cut:Paper.Lattice M)(ω:ℂ)
local notation "GA"=>fun z=>actualOldOccupiedGlobalProtectedGraphAverage432 (G z) ω
local notation "SA"=>fun z=>actualOldOccupiedGlobalProtectedScalarAverage432 (S z) cut ω
variable (id:ActualHeldPhysicalPathIdentity GA z0)
variable (keep:∀i j,Finset ((GA z0).Path i j))
variable (shape:∀z i j,(SA z0).Path i j≃(SA z).Path i j)
local notation "D"=>actualOldOccupiedCompleteProtectedGraphHeld432 GA z0 id cut keep
local notation "SL"=>actualOldOccupiedCompleteProtectedScalarHeldShape432 z0 SA shape
local notation "Dn"=>actualOldNativeCoarseHeldPath432 M cut D
local notation "SLn"=>actualOldNativeCoarseHeldPath432 M cut SL
variable (gKey:∀h w i j,(G z0 h w).Path i j→Orbit)
variable (sKey:∀h w i j,(S z0 h w).Path i j→Orbit)

local instance : Fintype (ActualPostGraphKey Dn.shape):=by
  letI:∀i j:NS,Fintype (Dn.shape.Path i j):=Dn.shape.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLn.shape):=by
  letI:∀i:NS,Fintype (SLn.shape.Path i i):=fun i=>SLn.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Dn.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLn.shape):=Classical.decEq _
variable {E Seed K Optional:Type}[Fintype E][DecidableEq E]
 [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:ActualStageExponentKey Dn.shape SLn.shape E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank


variable {N:ℕ+}{J:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (Q:ActualOldOccupiedPostOrbitRegister432 N M Orbit)
variable (orbPacket:Orbit→ActualOldCurrentReadPacket432 N.val M.val J)
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)
variable (packet0:Key→ActualOldCurrentReadPacket432 N.val M.val J)
local notation "orbit"=>actualOldCompleteHAveragedNativePostOrbit432 G S z0 cut ω id keep shape
  gKey sKey mult Bset Kset O

def actualOldCompleteHAveragedSelectedPostPhysicalRead432(k:Key):
    ActualOrdinaryDecoratedRead N.val M.val:=
  actualOldCompleteHAveragedPostDecoratedRead432 Q orbit read0 k

def actualOldCompleteHAveragedSelectedPostPhysicalPacket432(k:Key):
    ActualOldCurrentReadPacket432 N.val M.val J:=
  actualOldCompleteHAveragedPostPacket432 orbit orbPacket packet0 k

theorem actualOldCompleteHAveragedSelectedPostChannelRead432(L:ℕ)(k:Key)(q:Orbit)
    (h:orbit k=some q)(a:H):
    ordinaryOutputCompleteSupport L (Q.physicalRead a q)⊆
      ordinaryOutputCompleteSupport L
        (actualOldCompleteHAveragedSelectedPostPhysicalRead432 G S z0 cut ω id keep shape
          gKey sKey mult Bset Kset O Q read0 k):=
  actualOldCompleteHAveragedPostReadChannel432 Q orbit read0 L k q h a

end
end Step17Source.Occupied.Marked
