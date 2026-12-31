import Step05ActualFirstOriginalRepairWeakFaceRoster432
import Step05ActualOriginalMIDDeclaredStencilOwner432

/-! Actual reverse possible-change test parser for the first two
references, using original typed chosen tests and literal repair
weak-face lists. The remaining tests are the actual complete
predictor/clip stencil (including proof-fill faces), not a ball or
numerical changed-set test. This defines an allowed original
fixed possible stencil once these actual source lists are registered.
It is not asserted identical to an independently supplied C. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualChosenSeedSector851
  XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairReferenceCell851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable {FC CC:Type*}
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FC))
variable (CO:CellComplex (n:=M.val)(Cell:=CC))
variable (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)
variable (predictorFine:Link N.val→Finset F)
variable (predictorCoarse:Link N.val→Finset C)
variable (predictorNoise:Link N.val→Finset B)

/-- Original full test roster: independent reference repair faces
computed from actual owner closures, plus original actual compatible
clip/predictor proof-fill tests, not numerical read lists alone. -/
def actualFirstOriginalWeakFineTests432 (e:Link N.val):Finset F:=
  actualFirstFineOwnedRepairWeakFaces432 N M X CF cutFine cutMid e∪predictorFine e

def actualFirstOriginalWeakCoarseTests432 (e:Link N.val):Finset C:=
  actualFirstCoarseOwnedRepairWeakFaces432 N M L X CO e∪predictorCoarse e

variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))

/-- Coarse physical failure tests read actual incident output-site
flags. Retain ALL real incident flag seeds, not just one base. -/
def actualFirstOriginalSeedTouchesTest432 (e:Link N.val)
    (s:actualChosenSeeds Sf Sn Bad):Prop:=
  match s.val with
  | .inl p=>p∈actualFirstOriginalWeakFineTests432 N M X CF cutFine cutMid predictorFine e
  | .inr (.inl b)=>b∈predictorNoise e
  | .inr (.inr x)=>∃p∈actualFirstOriginalWeakCoarseTests432 N M L X CO predictorCoarse e,
      x∈outputFaceIncident X p

def actualFirstOriginalPossibleStencil432 (s:actualChosenSeeds Sf Sn Bad):
    Finset (Link N.val):=by
  classical
  exact Finset.univ.filter fun e=>actualFirstOriginalSeedTouchesTest432
    N M L X CF CO cutFine cutMid predictorFine predictorCoarse predictorNoise Sf Sn Bad e s

def actualFirstOriginalPossibleChangedMID432:Finset (Link N.val):=by
  classical
  exact Finset.univ.biUnion
    (actualFirstOriginalPossibleStencil432 N M L X CF CO cutFine cutMid
      predictorFine predictorCoarse predictorNoise Sf Sn Bad)

/-- Outside the fixed declared possible stencil, none of the
original selected typed fine/noise tests is in the complete parser. -/
theorem actualFirstOriginalOutsidePossibleNoTyped432 (e:Link N.val)
    (he:e∉actualFirstOriginalPossibleChangedMID432 N M L X CF CO cutFine cutMid
      predictorFine predictorCoarse predictorNoise Sf Sn Bad):
    (∀p∈actualFirstOriginalWeakFineTests432 N M X CF cutFine cutMid predictorFine e,p∉Sf) ∧
    (∀b∈predictorNoise e,b∉Sn) ∧
    (∀p∈actualFirstOriginalWeakCoarseTests432 N M L X CO predictorCoarse e,
      Disjoint (outputFaceIncident X p) Bad):=by
  classical
  have hn:∀s:actualChosenSeeds Sf Sn Bad,
      ¬actualFirstOriginalSeedTouchesTest432 N M L X CF CO cutFine cutMid
       predictorFine predictorCoarse predictorNoise Sf Sn Bad e s:=by
    intro s hs
    apply he
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp hSf
    let s:actualChosenSeeds Sf Sn Bad:=⟨.inl p,by simp [actualChosenSeeds,hSf]⟩
    exact hn s hp
  · intro b hb hSn
    let s:actualChosenSeeds Sf Sn Bad:=⟨.inr (.inl b),by simp [actualChosenSeeds,hSn]⟩
    exact hn s hb
  · intro p hp
    apply Finset.disjoint_left.mpr
    intro x hx hBad
    let s:actualChosenSeeds Sf Sn Bad:=⟨.inr (.inr x),by simp [actualChosenSeeds,hBad]⟩
    exact hn s ⟨p,hp,hx⟩

/-- Outside parsed stencils on the original INTACT nonzero profile
sector, actual fine/noise defaults and true Bad(V) force the complete
literal weak test bounds. This never re-tests omitted defaults on a
separated activity. The actual predictor/clip list completeness
and Repair §3 comparison are needed to conclude X=Vs. -/
theorem actualFirstOriginalOutsidePossibleWeak432 (e:Link N.val)
    (he:e∉actualFirstOriginalPossibleChangedMID432 N M L X CF CO cutFine cutMid
      predictorFine predictorCoarse predictorNoise Sf Sn Bad)
    (χ:ℝ→ℝ)(δ W:ℝ)(hδ:0<δ)(hW:0<W)(ht:0<X.t)
    (hχ:∀z,4≤z→χ z=0)
    (hFine:∀p,p∉Sf→smallProfile χ (δ*X.t) (chord (X.fineGroup p))≠0)
    (hNoise:∀b,b∉Sn→smallProfile χ (W*X.t) (chord (X.noiseGroup b))≠0)
    (hBad:Bad=actualOutputBadSites X):
    (∀p∈actualFirstOriginalWeakFineTests432 N M X CF cutFine cutMid predictorFine e,
       chord (X.fineGroup p)≤2*(δ*X.t)) ∧
    (∀b∈predictorNoise e,chord (X.noiseGroup b)≤2*(W*X.t)) ∧
    (∀p∈actualFirstOriginalWeakCoarseTests432 N M L X CO predictorCoarse e,
       chord (X.coarseGroup p)≤X.tc):=by
  obtain ⟨hf,hn,hc⟩:=actualFirstOriginalOutsidePossibleNoTyped432 N M L X CF CO cutFine cutMid
    predictorFine predictorCoarse predictorNoise Sf Sn Bad e he
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact actualSmallProfileUpper χ _ _ (mul_pos hδ ht) hχ (hFine p (hf p hp))
  · intro b hb
    exact actualSmallProfileUpper χ _ _ (mul_pos hW ht) hχ (hNoise b (hn b hb))
  · intro p hp
    by_contra! h
    have hx:toNativeSite (X.cx p)∈Bad:=by rw [hBad];exact actualFlaggedFaceBaseInBad X p h
    exact (Finset.disjoint_left.mp (hc p hp)) (by simp [outputFaceIncident]) hx

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstOriginalOutsidePossibleWeak432
