import B7ActualOldOccupiedAveragedPostOrbitKey432

/-! Direct actual complete transformed post orbit READ and
numeric metadata from the same physical selected chart.
Each pulled numerical record corresponds to the genuine
original physical transformed path/argument/read register.
Physical own-window closure and common complete remote
decision are produced from the actual full raw support;
hard regular links are pulled back through actual signed
stored map. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualGeneratedSeedGeometry851 ActualGeneratedAffineMask851
  ActualSelectedGramWindowBinding851 ActualOrdinaryProjectedComponentWindow851
  ActualRepairReferenceCell851 ActualNativeSignedRootedPredictor851
noncomputable section
variable {N M:ℕ+}{Seed Key I J:Type}
  [Fintype Seed][DecidableEq Key][Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (spin:ActualSmoothOccupiedStep)(cutC:Paper.Lattice M)(cut:ℕ)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)(tc rsel:ℝ)
variable (w:Windows J (Link N.val×Fin 3))
variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (forest:ActualAuxiliaryForestPaths N.val)
variable (xiF:Link N.val→Finset (NativeSite N.val))
variable (xiC:Link M.val→Finset (NativeSite M.val))
local notation "H"=>ActualStationaryHChannel
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val J
local notation "IK"=>H×Key
local instance:DecidableEq IK:=Classical.decEq _

/-- Actual registered pulled numerical rectangle/arguments,
and exact COMPLETE physical transformed record. Physical
record includes signed predecessor/path, root and actual
complete negative tests, raw/unit Scl and paired scalar reads,
not unrelated arbitrary hulls. Their exact signed physical
correspondence and root transport are original source receipts. -/
variable (pulled:H→Key→ActualOldOccupiedPostPathRegister432 N M)
variable (physical:IK→ActualOldOccupiedPostPathRegister432 N M)
variable (base:IK→ActualOrdinaryDecoratedRead N.val M.val)
local notation "PGeo"=>actualOldOccupiedPostFullWindowGeometry432 T cutC cut sites r tree tc rsel
  w RF RC forest xiF xiC physical base
local notation "PRead"=>actualOldOccupiedPostFullWindowDecorated432 T cutC cut sites r tree tc rsel
  w RF RC forest xiF xiC physical base
local notation "PPkt"=>actualOldOccupiedPostWindowPacket432 T cutC cut sites r tree tc rsel
  w RF forest physical

/-- Exact original numeric pulled hard roster is the inverse
image of the actual PHYSICAL regular raw argument links by
the true root signed stored map, not fresh active choice. -/
def actualOldOccupiedPostPulledHard432(h:H)(k:Key):Finset (Link N.val):=by
  classical
  exact Finset.univ.filter fun e=>actualOldOccupiedSignedRootFineStored432 spin cutF 0 h e∈(PGeo (h,k)).hard

def actualOldOccupiedPostPulledNumeric432(h:H)(k:Key):ActualOldOccupiedPostPhysicalGeometry432 N M where
  cut:=(pulled h k).cut
  len:=(pulled h k).len
  remote:=(PGeo (h,k)).remote
  hull:=(pulled h k).hull
  args:=(pulled h k).args
  hard:=actualOldOccupiedPostPulledHard432 T spin cutC cut sites r tree tc rsel w RF RC forest xiF xiC physical base h k
  remainingGood:=(pulled h k).remainingGood

variable (sameShort:∀h h' k,((pulled h k).len≤(pulled h k).cut)↔
  ((pulled h' k).len≤(pulled h' k).cut))
variable (hPhysicalShort:∀h k,((pulled h k).len≤(pulled h k).cut)↔
  ((physical (h,k)).len≤(physical (h,k)).cut))

/-- Direct symmetric decision and full physical orbit source.
Every h uses actual own pulled numerical hull but its
remoteness is produced from actual physical complete reads
and then conjoined in consumer. -/
def actualOldOccupiedPostPhysicalOrbitRegister432:
    ActualOldOccupiedPostOrbitRegister432 N M Key where
  numeric:=actualOldOccupiedPostPulledNumeric432 T spin cutC cut sites r tree tc rsel
    w RF RC forest xiF xiC pulled physical base
  physicalRead:=fun h k=>PRead (h,k)
  sameShort:=sameShort

/-- Original per-channel complete physical packets enter
the actual orbit union. This is structural read union, not
an extra numerical factor or extra Gaussian. -/
def actualOldOccupiedPostOrbitPacket432(k:Key):Packet:=
  ((Finset.univ:Finset H).toList.map (fun h=>PPkt (h,k))).foldr
    actualOldCurrentReadPacketUnion432 {}

/-- Actual complete orbit remote fail on a short source has
one real physical deciding seed in the actual full orbit read
union. Exact original window-augmented remoteness donor. -/
theorem actualOldOccupiedPostPhysicalOrbitFailedSeed432(k:Key)(h:H)
    (hshort:(pulled h k).len≤(pulled h k).cut)
    (hf:actualOldOccupiedPostOrbitRemote432
      (actualOldOccupiedPostPhysicalOrbitRegister432 T spin cutC cut sites r tree tc rsel
        w RF RC forest xiF xiC pulled physical base sameShort) k=false):
    ∃s:Seed,∃y∈sites s,y∈ordinaryOutputCompleteSupport step.L
      (actualOldOccupiedPostOrbitPhysicalRead432
        (actualOldOccupiedPostPhysicalOrbitRegister432 T spin cutC cut sites r tree tc rsel
          w RF RC forest xiF xiC pulled physical base sameShort) k):=by
  apply actualOldOccupiedPostOrbitFailureWitness432 _ step.L sites _ k h hshort hf
  intro h' k' hl hf'
  let bw:=actualOldOccupiedPostWindowBase432 T cutC cut sites r tree tc rsel
    w RF forest physical base
  obtain ⟨s0,y,hy,hD⟩:=actualOldOccupiedPostFailedTrueSeed432 step.L RF RC forest xiF xiC
    physical bw sites r tree (h',k') ((hPhysicalShort h' k').1 hl) hf'
  refine ⟨s0,y,hy,?_⟩
  exact Finset.mem_union_right _ hD

end
end Step17Source.Occupied.Marked
