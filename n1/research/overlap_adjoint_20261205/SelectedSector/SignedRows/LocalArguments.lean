import SignedRows.LocalSeries
import GroupedPaths.ContinuedPair

/-! Branching into raw, inherited and comparison slots and antisymmetrizing the actual ordered pair preserve the endpoint walks. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]

open OriginalActualThreeListArgumentMatrices948 OriginalOffcapInheritedThreeListPair948
variable {Ω F G J : Type} [MeasurableSpace Ω] {U : Ω → Config m} {α : ℝ}
    {X : F → Site m} {Y : G → Site m} {Z : J → Site m}
    {Pplus J₀ Pc Pminus P M Mc : Paths Ω α F F} {Ep : Paths Ω α G F} {Eh : Paths Ω α F G}

def slotSite (X : F → Site m) : ActualSlots F → Site m :=
  Sum.elim X (Sum.elim (Sum.elim X X) (Sum.elim X X))

theorem localData.continuePair {A : Paths Ω α F F} (u : localData U X X A)
    (side : F → ActualList) : localData U X X (continuation side A) := by
  have v := (u.scale (1/2)).add (u.transpose.scale (-1/2))
  constructor
  · intro i j
    unfold continuation
    dsimp only
    split
    · exact v.walks i j
    · exact u.walks i j
  intro i j
  by_cases e : side i = side j
  · rw [show (continuation side A).get i j =
      ((A.scale (1/2)).add (A.transpose.scale (-1/2))).get i j from if_pos e]
    exact v.meas i j
  rw [show (continuation side A).get i j = A.get i j from if_neg e]
  exact u.meas i j

variable [Fintype F] [DecidableEq F]

structure localArguments (U : Ω → Config m) (X : F → Site m)
    (Pplus J₀ Pc Pminus P : Paths Ω α F F) : Prop where
  plus : localData U X X Pplus
  charge : localData U X X J₀
  other : localData U X X Pc
  minus : localData U X X Pminus
  incoming : localData U X X P

variable (a : localArguments U X Pplus J₀ Pc Pminus P)

include a in
theorem localArguments.creation :
    localData U X (slotSite X) (GroupedPaths.creation Pplus J₀ Pc) :=
  (a.plus.mul a.charge).transpose.cols
    ((a.other.cols localData.zero).cols (localData.unit.cols localData.zero))

include a in
omit [Fintype F] in
theorem localArguments.removal :
    localData U (slotSite X) X (GroupedPaths.removal Pminus P) :=
  a.minus.rows ((localData.zero.rows a.incoming.adjoint).rows (localData.zero.rows localData.unit))

include a in
theorem localArguments.opened (ep : localData U Y X Ep) (eh : localData U X Y Eh) :
    localData U (slotSite X) (Sum.elim Y Y) (openPaths Pplus J₀ Pc Pminus P Ep Eh) :=
  (ep.mul a.creation).transpose.cols (a.removal.mul eh)

include a in
theorem localArguments.paired (i : localData U X X M) (j : localData U X X Mc) :
    localData U (slotSite X) (slotSite X) (pairPaths Pplus J₀ Pc Pminus P M Mc) :=
  (((a.removal.mul i).mul a.creation).transpose.add
    ((a.removal.mul j).mul a.creation)).continuePair actualSide

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.slotSite
#print axioms XuGap.SignedRows.localData.continuePair
#print axioms XuGap.SignedRows.localArguments
#print axioms XuGap.SignedRows.localArguments.creation
#print axioms XuGap.SignedRows.localArguments.removal
#print axioms XuGap.SignedRows.localArguments.opened
#print axioms XuGap.SignedRows.localArguments.paired
