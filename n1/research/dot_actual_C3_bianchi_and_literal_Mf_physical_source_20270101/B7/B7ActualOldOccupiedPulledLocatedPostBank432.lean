import B7ActualOldOccupiedProtectedPostHAverage432
import B7ActualOldOccupiedAxialUnmaskedHeld432

/-! Actual centered old numerical worker pulled by one signed
physical channel about a common coarse root. Read maps are
pulled on already centered true stored labels; fine affine
translation is L times actual coarse translation. Actual
same trial flat contour and old measured own-shift history,
not new fitted coefficients. Graph/scalar protected numeric
hull source still separate. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (η K arate:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldHistoryPhysicalStationary432 N)(Gout:ActualOldHistoryPhysicalStationary432 M)

/-- Exact same fromLocated worker but with already-centered
read maps, needed to orient those complete physical keys
before any new graph path is made. -/
def actualOldOccupiedHeldCenteredRead432
    (raw:Paper.GaugeField N)(p:ActualOldHistoryLocated432 N M)(ω:ℂ):
    ActualOldHistoryHeldBundle432 N M Read:=
  let g0:=Gin.incomingBank s p.X p.cutX rX arate
  let g1:=Gout.bank p.Ustar p.cutC rC s.L arate
  let W:=actualOldHistorySymSharpWickExplicit432 hs s p.X p.Vstar p.Ustar p.cutX p.cutC η K arate
    rX rVs rC g0 ω
  let D:=actualOldHistorySymGraphExplicit432 hs s p.X p.Ustar p.cutX p.cutC η K arate
    rX rC g0 g1 ω
  let P:=actualOldHistorySymContourExplicit432 hs s p.X p.Ustar p.cutX p.cutC η K arate
    rX rC g0 ω
  let P0:=actualOldHistorySymContourExplicit432 hs s (fun _=>1) (fun _=>1)
    p.cutX p.cutC η K arate rX rC (g0.scale 0) ω
  let uP:=actualOldHistorySymCompressionResolventBetweenIso432 hs s p.X (fun _=>1)
    p.Ustar (fun _=>1) p.cutX p.cutC η K arate rX rX rC rC g0 (g0.scale 0)
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ω ω 0 0
  ⟨raw,p,W,D,P,P0,fun i=>uP.shape i i⟩

theorem actualOldOccupiedHeldCenteredRead_original432
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (raw:Paper.GaugeField N)(p:ActualOldHistoryLocated432 N M)(ω:ℂ):
    actualOldOccupiedHeldCenteredRead432 hs s η K arate
      (rX∘actualCenteredFineRead N s.L cutF) (rVs∘actualCenteredFineRead N s.L cutF)
      (rC∘actualCenteredCoarseRead M cutC) Gin Gout raw p ω=
    actualOldOccupiedSymHeldFromLocated432 hs s cutF cutC η K arate
      rX rVs rC Gin Gout raw p ω:=rfl

variable (anchor:Paper.Lattice M)(h:ActualStationaryHChannel)
local notation "t"=>actualOldProtectedPostRootTranslation432 anchor h

/-- The actual coarse centered translation is lifted to the
fine centered physical root by L, NOT a second centered shift.
Each coordinate value denotes the physical coarse torus class;
any representative changes fine translation by N when N=LM. -/
def actualOldOccupiedFineRootTranslation432(s:ActualSmoothOccupiedStep)
    (anchor:Paper.Lattice M)(h:ActualStationaryHChannel):Paper.Lattice N:=
  fun i=>((s.L*(actualOldProtectedPostRootTranslation432 anchor h i).val:ℕ):ZMod N.val)

local notation "tf"=>actualOldOccupiedFineRootTranslation432 (N:=N) s anchor h

def actualOldOccupiedPullLocated432(p:ActualOldHistoryLocated432 N M):
    ActualOldHistoryLocated432 N M:=
  ⟨actualStationaryHPullField h tf p.X,
   actualStationaryHPullField h tf p.Vstar,
   actualStationaryHPullField h t p.Ustar,
   actualOldSignedPhysicalPulledCut432 h tf p.cutX,
   actualOldSignedPhysicalPulledCut432 h t p.cutC⟩

/-- Numerical channel constructor on the SAME existing actual
located raw/compatible/independent-reference values. The raw
ledger field is not used for scalar Scl here (raw Scl uses
its own actual physical signed V source). No transformed
repair is fabricated by this map: actual signed transformed
RHS reference source must prove this same value relation. -/
def actualOldOccupiedPulledLocatedPostBank432
    (raw:Paper.GaugeField N)(p:ActualOldHistoryLocated432 N M)(ω:ℂ):
    ActualOldHistoryHeldBundle432 N M Read:=
  actualOldOccupiedHeldCenteredRead432 hs s η K arate
    (rX∘actualStationaryHPositiveRead h tf)
    (rVs∘actualStationaryHPositiveRead h tf)
    (rC∘actualStationaryHPositiveRead h t)
    Gin Gout raw (actualOldOccupiedPullLocated432 s anchor h p) ω

end
end Step17Source.Occupied.Marked
