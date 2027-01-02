import ActualCorrectedRegionMandatoryOwnerJan02
import OriginalActualNativeSelectorCut851
import B7ActualOldLinkMaskGeneratedSeedRead432

/-! Source-only declared corrected comparison pad, on the actual
typed original seeds and true centered parent adjacency anchors.
No observed change or new numerical guard. Chosen at a delayed
stage before optional expansion; original local good stencil
must fit inside this pad. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualFiniteSU2OverlapU01
variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
variable {F B C K Flag : Type}
  [Fintype F][Fintype B][Fintype C][Fintype K][Fintype Flag]
  [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq K][DecidableEq Flag]
variable (X : Input (n:=N.val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K))
variable (L : ℕ) (cutN : Paper.Lattice N) (b : ℕ)
variable (flag : Flag → NativeSite M.val)
local notation "RawSeed" => F ⊕ (B ⊕ Flag)
local notation "anchors" => actualMIDOwnerAdjacencyProjection432 (M:=M) L cutN

/-- The literal same possible typed seed site set, before selecting
the original fine/noise partition and actual coarse flag roster. -/
def actualCorrectedPossibleSeedSitesJan02 (s : RawSeed) : Finset (NativeSite M.val) :=
  Sum.elim (physicalFineIncident X L)
    (Sum.elim (physicalNoiseIncident X) (fun f=>{flag f})) s

/-- A deliberately padded union of the actual delayed local
stencils. All adjacency anchors fit within radius b of the
source seed sites; this is a geometric declaration, not a new
test on raw links or on the actual field value. -/
def actualCorrectedPhysicalPadJan02 (s : RawSeed) :
    Finset (ActualMidStoredLink432 N) := by
  classical
  exact Finset.univ.filter (fun e=>∀x∈anchors e,∃y∈
    actualCorrectedPossibleSeedSitesJan02 X L flag s,dist x y≤(b:ℝ))

variable (Sf : Finset F) (Sn : Finset B) (Bad : Finset Flag)
local notation "Seed" => actualChosenSeeds Sf Sn Bad
local notation "sites" => generatedSeedSites X L flag Sf Sn Bad

def actualCorrectedSelectedPadJan02 (s : Seed) :
    Finset (ActualMidStoredLink432 N) :=
  actualCorrectedPhysicalPadJan02 X L cutN b flag s.val

def actualCorrectedSelectedDeclaredUnionJan02 :
    Finset (ActualMidStoredLink432 N) := by
  classical
  exact (Finset.univ : Finset Seed).biUnion
    (actualCorrectedSelectedPadJan02 X L cutN b flag Sf Sn Bad)

/-- Exact physical adjacency margin in the original H500 graph.
No separate guessed owner radius. -/
theorem actualCorrectedSelectedPadOwnerMarginJan02 (s : Seed)
    (e : ActualMidStoredLink432 N)
    (he : e∈actualCorrectedSelectedPadJan02 X L cutN b flag Sf Sn Bad s) :
    anchors e⊆originalFullSeedHalo851 sites (b:ℝ) s := by
  classical
  intro x hx
  unfold actualCorrectedSelectedPadJan02 actualCorrectedPhysicalPadJan02 at he
  have h := (Finset.mem_filter.mp he).2 x hx
  obtain ⟨y,hy,hd⟩ := h
  unfold originalFullSeedHalo851
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,y,?_,?_⟩
  · exact hy
  · have hb : 0≤(b:ℝ) := by positivity
    linarith

/-- Every actual original local change whose physical complete
adjacency anchors fit in the chosen delayed geometric pad is
present. The original good-stencil proof supplies that margin
from its actual failed fine/noise/coarse seed on intact sectors. -/
theorem actualCorrectedSelectedPadContainsJan02 (s : Seed)
    (e : ActualMidStoredLink432 N)
    (h : ∀x∈anchors e,∃y∈sites s,dist x y≤(b:ℝ)) :
    e∈actualCorrectedSelectedDeclaredUnionJan02 X L cutN b flag Sf Sn Bad := by
  classical
  unfold actualCorrectedSelectedDeclaredUnionJan02
  apply Finset.mem_biUnion.mpr
  refine ⟨s,Finset.mem_univ _,?_⟩
  unfold actualCorrectedSelectedPadJan02 actualCorrectedPhysicalPadJan02
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

/-- Complete possible selected seed labels for this particular
potential-update membership query. This predicate uses only
fixed geometric sites/anchors, and includes negative selections.
Do not equate selected seed membership with a numerical
coordinate coefficient or selector value. -/
def actualCorrectedPadSeedQueryJan02(e : ActualMidStoredLink432 N) :
    Finset RawSeed := by
  classical
  exact Finset.univ.filter
    (fun s=>e∈actualCorrectedPhysicalPadJan02 X L cutN b flag s)

theorem actualCorrectedPadMembershipReadJan02
    (Sf' : Finset F) (Sn' : Finset B) (Bad' : Finset Flag)
    (e : ActualMidStoredLink432 N)
    (h : ∀s∈actualCorrectedPadSeedQueryJan02 X L cutN b flag e,
      s∈actualChosenSeeds Sf Sn Bad ↔ s∈actualChosenSeeds Sf' Sn' Bad') :
    e∈actualCorrectedSelectedDeclaredUnionJan02 X L cutN b flag Sf Sn Bad ↔
      e∈actualCorrectedSelectedDeclaredUnionJan02 X L cutN b flag Sf' Sn' Bad' := by
  classical
  unfold actualCorrectedSelectedDeclaredUnionJan02
  constructor
  · intro he
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp he
    have hq := (Finset.mem_filter.mpr ⟨Finset.mem_univ s.val,hs⟩ :
      s.val∈actualCorrectedPadSeedQueryJan02 X L cutN b flag e)
    let s' : actualChosenSeeds Sf' Sn' Bad' := ⟨s.val,(h s.val hq).mp s.property⟩
    exact Finset.mem_biUnion.mpr ⟨s',Finset.mem_univ _,hs⟩
  · intro he
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp he
    have hq := (Finset.mem_filter.mpr ⟨Finset.mem_univ s.val,hs⟩ :
      s.val∈actualCorrectedPadSeedQueryJan02 X L cutN b flag e)
    let s' : actualChosenSeeds Sf Sn Bad := ⟨s.val,(h s.val hq).mpr s.property⟩
    exact Finset.mem_biUnion.mpr ⟨s',Finset.mem_univ _,hs⟩

end Step17Source.Occupied.Marked
