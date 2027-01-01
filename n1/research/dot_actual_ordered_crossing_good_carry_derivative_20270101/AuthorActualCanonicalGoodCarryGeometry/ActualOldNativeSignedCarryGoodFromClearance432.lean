import ActualOldNativeSignedCarryLowerMetric432
import ActualOldNativeGoodCarryRetainedBall432
import ActualOldNativeOutputBadClearance432
/-! Every actual signed carry/relaxed-selector face is good when
its complete physical lower-corner read fits the actual generated
seed-free coarse ball. Original native Bad roster, exact same raw
V, actual signed chord; no artificial selected truth table. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(V Q:Config M.val)(cut:ℕ)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset (NativeSite M.val))
local notation "sites"=>generatedSeedSites X step.L id Sf Sn Bad

theorem actualOldNativeSignedCoarseFaceGoodFromClearance432
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (h:H)(x:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(R:ℝ)(ht:0≤v.tc)
    (hFar:∀s:actualChosenSeeds Sf Sn Bad,∀y∈sites s,
      R+2<dist (toNativeSite (actualOldNativeAffineSignedSite432 h x)) y)
    (q:RegisteredFace M.val)(hq:dist (toNativeSite x) (toNativeSite q.1)≤R):
    chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) q.1
      (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))≤v.tc:=by
  let i:=orderedFaceAxis q.2 0
  let j:=orderedFaceAxis q.2 1
  have hd:=actualOldNativeSignedCarryLowerMetric432 h x q.1 i j
  have hd':dist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (actualOldNativeAffineSignedLower432 h q.1 i j))≤R+2:=by linarith
  have hc:=actualOldNativeOutputBadCoarseBall432 S step row v U Ubar V Q cut
    Sf Sn Bad hBad (toNativeSite (actualOldNativeAffineSignedSite432 h x)) (R+2)
    ht hFar (actualOldNativeAffineSignedLower432 h q.1 i j) hd' (h.1 i) (h.1 j)
  change chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) q.1 i j)≤v.tc
  rw [actualOldNativeAffineSignedPlaquetteChord432]
  exact hc

theorem actualOldNativeSignedCarryGoodFromClearance432
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (h:H)(x:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(R0 Rg:ℝ)(hRg:0≤Rg)(ht:0<v.tc)(hr:0<v.rsel)
    (hdelay:v.rsel*Real.log (2/v.tc)≤Rg)
    (hFar:∀s:actualChosenSeeds Sf Sn Bad,∀y∈sites s,
      R0+Rg+2<dist (toNativeSite (actualOldNativeAffineSignedSite432 h x)) y)
    (q:RegisteredFace M.val)(hq:dist (toNativeSite x) (toNativeSite q.1)≤R0)
    (Us Ubs:Config N.val)(Qs:Config M.val):
    let Xh:=registeredOrdinaryInput S step row v Us Ubs
      (actualOldNativeAffineSignedField432 V h) Qs cut
    chord (Xh.coarseGroup q)≤Xh.tc ∧ Xh.eval.maskc q=true:=by
  have hball:∀p:RegisteredFace M.val,registeredFaceDistance q p≤Rg→
      chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) p.1
        (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))≤v.tc:=by
    intro p hp
    have hd:dist (toNativeSite q.1) (toNativeSite p.1)≤Rg:=by
      rw [dist_comm]
      exact hp
    have hxp:dist (toNativeSite x) (toNativeSite p.1)≤R0+Rg:=
      (dist_triangle _ (toNativeSite q.1) _).trans (add_le_add hq hd)
    exact actualOldNativeSignedCoarseFaceGoodFromClearance432 S step row v U Ubar V Q cut
      Sf Sn Bad hBad h x (R0+Rg) ht.le hFar p hxp
  have hself:registeredFaceDistance q q≤Rg:=by
    change dist (toNativeSite q.1) (toNativeSite q.1)≤Rg
    simpa using hRg
  refine ⟨hball q hself,?_⟩
  exact actualOldNativeGoodCarryRetainedBall432 S step row v Us Ubs
    (actualOldNativeAffineSignedField432 V h) Qs cut q Rg ht hr hdelay hball
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCoarseFaceGoodFromClearance432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCarryGoodFromClearance432
