import ActualOldNativeAffectedAnchorCount432

/-! Full canonical unaffected/affected coarse registered face roster
for original p117. Neither an arbitrary subroster of good anchors
nor an independently provided flag is used. The original six
positive orientation labels above each coarse anchor are retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
def actualOldNativeCanonicalWeakFaceRoster432(R T:ℝ):Finset (RegisteredFace M.val):=by
  classical exact Finset.univ.filter (fun q=>actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q.1 R T)

theorem actualOldNativeCanonicalWeakFaceRosterMem432(R T:ℝ)(q:RegisteredFace M.val):
    q∈actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q cut R T↔
      actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q.1 R T:=by
  classical
  simp [actualOldNativeCanonicalWeakFaceRoster432]

theorem actualOldNativeAffectedWeakFaceComplement432(R T:ℝ):
    Finset.univ\actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q cut R T=
    (actualOldNativeAffectedAnchors432 S step row v U Ubar W Q cut R T).product (Finset.univ:Finset HistTwo):=by
  classical
  ext q
  simp [actualOldNativeCanonicalWeakFaceRoster432,actualOldNativeAffectedAnchors432]

theorem actualOldNativeAffectedWeakFaceCard432(R T:ℝ):
    (Finset.univ\actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q cut R T).card=
      6*(actualOldNativeAffectedAnchors432 S step row v U Ubar W Q cut R T).card:=by
  classical
  rw [actualOldNativeAffectedWeakFaceComplement432]
  have h:Fintype.card HistTwo=6:=by decide
  have hc:=Finset.card_product (actualOldNativeAffectedAnchors432 S step row v U Ubar W Q cut R T) (Finset.univ:Finset HistTwo)
  rw [Finset.card_univ,h] at hc
  exact hc.trans (Nat.mul_comm _ _)

theorem actualOldNativeAffectedWeakFaceBound432(R T:ℝ):
    (Finset.univ\actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q cut R T).card≤
    24*(2*⌊R⌋₊+1)^4*(actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T).card+
    12*(2*⌊R⌋₊+1)^4*(actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T).card:=by
  classical
  let b:=⌊R⌋₊
  have hc:=actualOldNativeAffectedAnchorsCount432 S step row v U Ubar W Q cut R T b
    (fun q y h=>Nat.le_floor h)
  rw [actualOldNativeAffectedWeakFaceCard432]
  calc
    _≤6*(4*(2*b+1)^4*(actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T).card+
      2*(2*b+1)^4*(actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T).card):=
      Nat.mul_le_mul_left _ hc
    _=_:=by dsimp [b];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalWeakFaceRosterMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedWeakFaceComplement432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedWeakFaceCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedWeakFaceBound432
