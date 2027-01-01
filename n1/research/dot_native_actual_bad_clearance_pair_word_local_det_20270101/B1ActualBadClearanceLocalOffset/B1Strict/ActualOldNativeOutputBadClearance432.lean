import ActualOldNativeAffectedInnerOwner432
import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldNativeOrderedPlaquetteChord432
/-! Exact original (7.3) Bad output sites from all four true coarse
face corners, as in immutable OriginalActualOutputBadMagnitudeCoverage851
source SHA256 87c3a49f... . The original owner-only flaggedOutputSet
is the literal finite filter tc<chord, no score-dependent cutoff. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance b1OutputBadN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OutputBadM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OutputBadMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(V Q:Config M.val)(cut:ℕ)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
def actualOldNativeOutputBadSites432:Finset (NativeSite M.val):=by
  classical
  exact (Finset.univ.filter fun q:RegisteredFace M.val=>v.tc<chord ((X).coarseGroup q)).biUnion
    (fun q=>{toNativeSite ((X).cx q),toNativeSite (advance ((X).cx q) ((X).cμ q)),
      toNativeSite (advance ((X).cx q) ((X).cν q)),
      toNativeSite (advance (advance ((X).cx q) ((X).cμ q)) ((X).cν q))})
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset (NativeSite M.val))
local notation "sites"=>generatedSeedSites X step.L id Sf Sn Bad

theorem actualOldNativeOutputBadBaseSeed432
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (q:RegisteredFace M.val)(hq:v.tc<chord ((X).coarseGroup q)):
    ∃s:actualChosenSeeds Sf Sn Bad,toNativeSite ((X).cx q)∈sites s:=by
  classical
  let x:=toNativeSite ((X).cx q)
  have hx:x∈Bad:=by
    rw [hBad]
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,by simp [x]⟩
  let s:actualChosenSeeds Sf Sn Bad:=⟨Sum.inr (Sum.inr x),by simp [actualChosenSeeds,hx]⟩
  exact ⟨s,by simp [generatedSeedSites,s,x]⟩

theorem actualOldNativeOutputBadClearance432
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (z:NativeSite M.val)(R:ℝ)
    (hFar:∀s:actualChosenSeeds Sf Sn Bad,∀x∈sites s,R<dist z x)
    (q:RegisteredFace M.val)(hq:dist z (toNativeSite ((X).cx q))≤R):
    chord ((X).coarseGroup q)≤v.tc:=by
  by_contra! h
  obtain ⟨s,hs⟩:=actualOldNativeOutputBadBaseSeed432 S step row v U Ubar V Q cut Sf Sn Bad hBad q h
  exact (not_lt_of_ge hq) (hFar s _ hs)

private def b1ActualOldPositivePair432(j k:Fin 4)(h:j<k):HistTwo:=
  ⟨{j,k},Finset.card_pair (ne_of_lt h)⟩

private theorem b1ActualOldPositivePairAxes432(j k:Fin 4)(h:j<k):
    orderedFaceAxis (b1ActualOldPositivePair432 j k h) 0=j ∧
    orderedFaceAxis (b1ActualOldPositivePair432 j k h) 1=k:=by
  constructor
  · simp [orderedFaceAxis,b1ActualOldPositivePair432,Finset.min'_pair,min_eq_left h.le]
  · simp [orderedFaceAxis,b1ActualOldPositivePair432,Finset.max'_pair,max_eq_right h.le,
      show (1:Fin 2)≠0 by decide]

theorem actualOldNativeOutputBadCoarseBall432
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (z:NativeSite M.val)(R:ℝ)(htc:0≤v.tc)
    (hFar:∀s:actualChosenSeeds Sf Sn Bad,∀x∈sites s,R<dist z x)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(hx:dist z (toNativeSite x)≤R):
    ∀i j:Fin 4,chord (plaquetteGroup V x i j)≤v.tc:=by
  apply actualOldNativeOrderedPlaquetteChord432 V x v.tc htc
  intro i j hij
  let q:RegisteredFace M.val:=(x,b1ActualOldPositivePair432 i j hij)
  have h:=actualOldNativeOutputBadClearance432 S step row v U Ubar V Q cut Sf Sn Bad hBad z R hFar q hx
  change chord (plaquetteGroup V x (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))≤v.tc at h
  rw [(b1ActualOldPositivePairAxes432 i j hij).1,(b1ActualOldPositivePairAxes432 i j hij).2] at h
  exact h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOutputBadBaseSeed432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOutputBadClearance432

#print axioms Step17Source.Occupied.Marked.actualOldNativeOutputBadCoarseBall432
