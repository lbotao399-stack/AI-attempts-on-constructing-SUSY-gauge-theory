import B7ActualOldOccupiedSignedRootPhysicalInput432
import B7ActualOldOccupiedPostOrbitRegister432

/-! Actual transformed protected graph on SAME raw completion,
same literal pulled centered occupied history, physical
relative a and V at each channel, and actual unmasked axial
filled short field with the SAME PULLED AP cut. This is the
numerical channel supplier consumed by the finite H-average.
True complete transformed label/geometry/orbit remote/read
receipts remain. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K arate:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldHistoryPhysicalStationary432 N)(Gout:ActualOldHistoryPhysicalStationary432 M)
variable (V:Config M.val)(p:(A.used→ℝ)→ActualOldHistoryLocated432 N M)
variable (anchor:Paper.Lattice M)(h:ActualStationaryHChannel)
local notation "tf"=>actualOldOccupiedFineRootTranslation432 (N:=N) s anchor h
local notation "tc"=>actualOldProtectedPostRootTranslation432 anchor h
local notation "rXh"=>rX∘actualStationaryHPositiveRead h tf
local notation "rVsh"=>rVs∘actualStationaryHPositiveRead h tf
local notation "rCh"=>rC∘actualStationaryHPositiveRead h tc
local notation "pH" z=>actualOldOccupiedPullLocated432 s anchor h (p z)
local notation "Vh"=>actualOldOccupiedSignedRootCoarseField432 cutC anchor h V
local notation "ah" z=>actualOldOccupiedSignedRootHeldRelative432 s cutF anchor h A z
local notation "raw" z=>actualNativeFieldToPaper N cutF (A.rawNative z)
local notation "B" z ω=>actualOldOccupiedHeldCenteredRead432 hs s η K arate
  rXh rVsh rCh Gin Gout (raw z) (pH z) ω

/-- True short unmasked numerical fill in pulled native
coordinates, then use SAME pulled AP cut as raw channel.
Original independent Vs/P1 is irrelevant only in this
graph/closed scalar analytic worker. -/
def actualOldOccupiedPulledAxialLocated432
    (H:ActualOldOccupiedShortAxialHull432 N M)(z:A.used→ℝ):
    ActualOldHistoryLocated432 N M:=
  let q:=actualOldOccupiedAxialLocated432 H s.L Vh (ah z) cutF cutC
  ⟨q.X,q.Vstar,q.Ustar,(pH z).cutX,(pH z).cutC⟩

def actualOldOccupiedPulledGraphShape432
    (z:A.used→ℝ)(q q':ActualOldHistoryLocated432 N M)
    (hF:q.cutX=q'.cutX)(hC:q.cutC=q'.cutC)(ω ω':ℂ):
    ActualOldColorPathLiftIso432
      (actualOldOccupiedHeldCenteredRead432 hs s η K arate rXh rVsh rCh Gin Gout (raw z) q ω).graph
      (actualOldOccupiedHeldCenteredRead432 hs s η K arate rXh rVsh rCh Gin Gout (raw z) q' ω').graph:=by
  let g:=Gin.incomingBank s q.X q.cutX rXh arate
  let g':=Gin.incomingBank s q'.X q'.cutX rXh arate
  let o:=Gout.bank q.Ustar q.cutC rCh s.L arate
  let o':=Gout.bank q'.Ustar q'.cutC rCh s.L arate
  let uG:=Gin.incomingLiftIso s q.X q'.X q.cutX rXh rXh arate
  let uO:ActualOldColorPathLiftIso432 o o':=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let u:=actualOldHistorySymGraphBetweenIso432 hs s q.X q'.X q.Ustar q'.Ustar q.cutX q.cutC
    η K arate rXh rCh g g' o o' uG uO ω ω'
  refine ⟨?_,?_⟩
  · simpa [actualOldOccupiedHeldCenteredRead432,actualOldHistorySymGraphExplicit432,
      hF,hC,g,g',o,o'] using u.shape
  · simpa [actualOldOccupiedHeldCenteredRead432,actualOldHistorySymGraphExplicit432,
      hF,hC,g,g',o,o'] using u.lift

variable (ω0:ℂ)(χout:ℝ→ℝ)(rout tIn:ℝ)(χhard:Link N.val→ℝ→ℝ)
variable (reg:∀(i j:SpinSite M),(B 0 ω0).graph.Path i j→
  ActualOldOccupiedPostPhysicalGeometry432 N M)
variable (hF:∀z,(pH 0).cutX=(pH z).cutX)
variable (hC:∀z,(pH 0).cutC=(pH z).cutC)

/-- The true raw current chart path label is transported
FROM one fixed structural actual base bank, never reselected
by a sampled z. Each geometry remote field is true common
all-H orbit decision. -/
def actualOldOccupiedPulledGraphBaseShape432(z:A.used→ℝ):
    ActualOldColorPathLiftIso432 (B 0 ω0).graph (B z ω0).graph:=by
  exact actualOldOccupiedPulledGraphShape432 A hs s η K arate rX rVs rC Gin Gout anchor h
    z (pH 0) (pH z) (hF z) (hC z) ω0 ω0

def actualOldOccupiedPulledGraphProtectedAt432
    (ω:ℂ)(z:A.used→ℝ)(i j:SpinSite M)(q0:(B 0 ω0).graph.Path i j):ActualColorBlock:=
  let H:=reg i j q0
  let q:=(actualOldOccupiedPulledGraphBaseShape432 A hs s η K arate rX rVs rC Gin Gout p anchor h
    ω0 hF hC z).shape i j q0
  let P:=B z ω
  let branch:=actualOldOccupiedPostBranch432 H.cut H.len H.remote
  match branch with
  | .shortSuccess=>
    let out:=actualOldOccupiedOuterProduct432 H.hull s.L Vh (ah z) H.args χout rout
    if out=0 then 0 else
      let pA:=actualOldOccupiedPulledAxialLocated432 A s cutF cutC V p anchor h H.hull z
      let L:=actualOldOccupiedHeldCenteredRead432 hs s η K arate rXh rVsh rCh Gin Gout (raw z) pA ω
      let e:=actualOldOccupiedPulledGraphShape432 A hs s η K arate rX rVs rC Gin Gout anchor h
        z (pH z) pA rfl rfl ω0 ω
      (out:ℂ) • actualOldOccupiedAxialUndoColor432 H.hull Vh
        (actualOldOccupiedGraphPhysicalSite432 cutC i) (actualOldOccupiedGraphPhysicalSite432 cutC j)
        (L.graph.coeff i j (e.shape i j q))
  | _=>
    let good:=actualOldOccupiedIncomingGood432
      (actualOldOccupiedSignedRootFineField432 s cutF anchor h (A.rawNative z)) tIn H.remainingGood
    let hard:=∏e∈H.hard,χhard e (Real.sqrt (∑c:Fin 3,(ah z (e,c))^2))
    if good then if hard=0 then 0 else
      let e:=actualOldOccupiedPulledGraphShape432 A hs s η K arate rX rVs rC Gin Gout anchor h
        z (pH z) (pH z) rfl rfl ω0 ω
      (hard:ℂ) • P.graph.coeff i j (e.shape i j q)
    else 0

/-- True full color channel graph source before the one
original new protection H average. Structural path/lift/
weights are from actual raw graph anchor; all actual
transformed protector reads added by complete external
physical orbit register BEFORE selected graph. -/
def actualOldOccupiedPulledGraphProtectedBank432(ω:ℂ)(z:A.used→ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  {(B 0 ω0).graph with coeff:=actualOldOccupiedPulledGraphProtectedAt432 A hs s cutF cutC η K arate
    rX rVs rC Gin Gout V p anchor h ω0 χout rout tIn χhard reg hF hC ω z}

end
end Step17Source.Occupied.Marked
