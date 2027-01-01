import B7ActualOldOccupiedAxialUnmaskedHeld432
import ActualOldHistorySymLiteralGraphShapeRead432
import ActualOldOccupiedPhysicalGuardedPrior432

/-! Actual geometric short occupied graph coefficient at its own
literal lifted label. Raw and analytic filled worker use same
physical history/centered cuts and true path shape. Inverse
axial frames restore full color tensor BEFORE resolving color.
Same original short/fail/long structural branch, one actual
profile on the coefficient, separate wave insertion. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualNativeSignedPathStokes948 ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

inductive ActualOldOccupiedPostBranch432 where
  | shortSuccess | failedShort | long

def actualOldOccupiedPostBranch432(cut len:ℕ)(remote:Bool):ActualOldOccupiedPostBranch432:=
  if len≤cut then if remote then .shortSuccess else .failedShort else .long

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K arate:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldHistoryPhysicalStationary432 N)(Gout:ActualOldHistoryPhysicalStationary432 M)
variable (raw:Paper.GaugeField N)(p p':ActualOldHistoryLocated432 N M)
local notation "B" ω=>actualOldOccupiedSymHeldFromLocated432 hs s cutF cutC η K arate
  rX rVs rC Gin Gout raw p ω
local notation "B'" ω=>actualOldOccupiedSymHeldFromLocated432 hs s cutF cutC η K arate
  rX rVs rC Gin Gout raw p' ω

/-- Shape only. Numerical differences between raw, axial filled
and zero-wave evaluation are genuine differences. Same measured
Gin/Gout and original complete physical route identity. -/
def actualOldOccupiedPostGraphShape432(hF:p.cutX=p'.cutX)(hC:p.cutC=p'.cutC)(ω ω':ℂ):
    ActualOldColorPathLiftIso432 (B ω).graph (B' ω').graph:=by
  let x:=rX ∘ actualCenteredFineRead N s.L cutF
  let c:=rC ∘ actualCenteredCoarseRead M cutC
  let g:=Gin.incomingBank s p.X p.cutX x arate
  let g':=Gin.incomingBank s p'.X p.cutX x arate
  let o:=Gout.bank p.Ustar p.cutC c s.L arate
  let o':=Gout.bank p'.Ustar p.cutC c s.L arate
  let uG:=Gin.incomingLiftIso s p.X p'.X p.cutX x x arate
  let uO:ActualOldColorPathLiftIso432 o o':=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let u:=actualOldHistorySymGraphBetweenIso432 hs s p.X p'.X p.Ustar p'.Ustar
    p.cutX p.cutC η K arate x c g g' o o' uG uO ω ω'
  -- grouped graph paths/lifts literally raw graph paths/lifts.
  refine ⟨?_,?_⟩
  · simpa [actualOldOccupiedSymHeldFromLocated432,actualOldHistorySymGraphExplicit432,
      hF,hC,g,g',o,o'] using u.shape
  · simpa [actualOldOccupiedSymHeldFromLocated432,actualOldHistorySymGraphExplicit432,
      hF,hC,g,g',o,o'] using u.lift

/-- Native uncentered output site of a literal centered
physical spin endpoint. Spin never enters this site frame. -/
def actualOldOccupiedGraphPhysicalSite432(cut:Paper.Lattice M)(i:SpinSite M):Site M.val:=
  (siteEquiv M cut).symm (i.1+actualCenteredCoarseShift M cut)

variable (ω0:ℂ)(i j:SpinSite M)(q:(B ω0).graph.Path i j)

/-- Same original raw path coefficient evaluated at another
wave, with actual shape transport (no finite keep reselection). -/
def actualOldOccupiedGraphRawAtWave432(ω:ℂ):ActualColorBlock:=
  (B ω).graph.coeff i j
    ((actualOldOccupiedPostGraphShape432 hs s cutF cutC η K arate rX rVs rC Gin Gout raw p p
      rfl rfl ω0 ω).shape i j q)

variable (h:ActualOldOccupiedShortAxialHull432 N M)
variable (V:Config M.val)(a:Link N.val×Fin 3→ℝ)
local notation "pA"=>actualOldOccupiedAxialLocated432 h s.L V a cutF cutC
variable (hF:p.cutX=pA.cutX)(hC:p.cutC=pA.cutC)

/-- True original unmasked short analytic coefficient on the
actual local axial-b/a proof fill, evaluated on the very same
graph path, then rotated back to the physical endpoints. -/
def actualOldOccupiedGraphShortAtWave432(ω:ℂ):ActualColorBlock:=
  let L:=actualOldOccupiedSymHeldFromLocated432 hs s cutF cutC η K arate rX rVs rC
    Gin Gout raw pA ω
  let e:=actualOldOccupiedPostGraphShape432 hs s cutF cutC η K arate rX rVs rC Gin Gout
    raw p pA hF hC ω0 ω
  actualOldOccupiedAxialUndoColor432 h V
    (actualOldOccupiedGraphPhysicalSite432 cutC i) (actualOldOccupiedGraphPhysicalSite432 cutC j)
    (L.graph.coeff i j (e.shape i j q))

/-- Single whole geometric tensor profile, NOT a separate
Mayer factor. Good is only the original still-required raw
predicate, and hard is complete regular fine argument product.
Zero case does not use the short invalid chart. -/
def actualOldOccupiedGraphProtectedAtWave432
    (branch:ActualOldOccupiedPostBranch432)(outer hard:ℝ)(good:Bool)(ω:ℂ):
    ActualColorBlock:=
  match branch with
  | .shortSuccess=>if outer=0 then 0 else (outer:ℂ) •
      actualOldOccupiedGraphShortAtWave432 hs s cutF cutC η K arate rX rVs rC Gin Gout raw p
        ω0 i j q h V a hF hC ω
  | _=>if good then if hard=0 then 0 else (hard:ℂ) •
      actualOldOccupiedGraphRawAtWave432 hs s cutF cutC η K arate rX rVs rC Gin Gout raw p
        ω0 i j q ω else 0

/-- Zero-wave and actual wave difference are one original
exponent coefficient split, before original exponent copies
and their multinomial/first-incidence divisor. -/
def actualOldOccupiedGraphWaveInsertion432
    (branch:ActualOldOccupiedPostBranch432)(outer hard:ℝ)(good:Bool)(ω:ℂ)(wave:Bool):
    ActualColorBlock:=
  let F:=actualOldOccupiedGraphProtectedAtWave432 hs s cutF cutC η K arate rX rVs rC Gin Gout raw p
    ω0 i j q h V a hF hC branch outer hard good
  if wave then F ω-F 0 else F 0

theorem actualOldOccupiedGraphWaveInsertionSum432
    (branch:ActualOldOccupiedPostBranch432)(outer hard:ℝ)(good:Bool)(ω:ℂ):
    actualOldOccupiedGraphWaveInsertion432 hs s cutF cutC η K arate rX rVs rC Gin Gout raw p
      ω0 i j q h V a hF hC branch outer hard good ω false+
    actualOldOccupiedGraphWaveInsertion432 hs s cutF cutC η K arate rX rVs rC Gin Gout raw p
      ω0 i j q h V a hF hC branch outer hard good ω true=
    actualOldOccupiedGraphProtectedAtWave432 hs s cutF cutC η K arate rX rVs rC Gin Gout raw p
      ω0 i j q h V a hF hC branch outer hard good ω:=by
  simp [actualOldOccupiedGraphWaveInsertion432]
  abel

end
end Step17Source.Occupied.Marked
