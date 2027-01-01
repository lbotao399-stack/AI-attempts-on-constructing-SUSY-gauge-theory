import B7ActualOldOccupiedAveragedPostOrbitKey432
import B7ActualOldNativeCoarseSelectedPost432

/-! Actual H-averaged post exponent bank chosen BEFORE
finite keep and native gas keys. The same selected graph
or scalar key decodes its complete original reanchored
physical orbit. No old naked D/SL key or independent
supplied post primitive. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.ActualGeneratedSeedGeometry851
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

/-- Actual fixed finite H graph path remembers its original
full path (including selected channel and proper/improper
underlying original endpoint). Reindex once to same native
centered physical endpoints. The Orbit source uses actual
geometric physical root, not arbitrary first endpoint. -/
def actualOldCompleteHAveragedNativeGraphOrbit432(i j:NS)(p:Dn.shape.Path i j):Orbit:=
  actualOldOccupiedAveragedGraphOrbitKey432 (G z0) ω gKey
    (actualCoarseCenteredSlot cut (actualOldNativeAuthorCoarseSlot432 M cut i)).1
    (actualCoarseCenteredSlot cut (actualOldNativeAuthorCoarseSlot432 M cut j)).1 p.val

def actualOldCompleteHAveragedNativeScalarOrbit432(i j:NS)(p:SLn.shape.Path i j):Orbit:=
  actualOldOccupiedAveragedScalarOrbitKey432 (S z0) cut ω sKey
    (actualOldNativeAuthorCoarseSlot432 M cut i) (actualOldNativeAuthorCoarseSlot432 M cut j) p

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

/-- This exact original current post role registry drives
the full physical orbit packet attached before original
gas graph. Old/mandatory/optional key is NOT an H post
path and retains its original own source. -/
def actualOldCompleteHAveragedNativePostOrbit432(k:Key):Option Orbit:=
  match actualOldSelectedPostRoleOfKey432 Dn SLn mult Bset Kset O k with
  | some (.inl p)=>some (actualOldCompleteHAveragedNativeGraphOrbit432 G z0 cut ω id keep gKey
      p.1 p.2.1 p.2.2)
  | some (.inr p)=>some (actualOldCompleteHAveragedNativeScalarOrbit432 S z0 cut ω shape sKey
      p.1 p.1 p.2)
  | _=>none

end
end Step17Source.Occupied.Marked
