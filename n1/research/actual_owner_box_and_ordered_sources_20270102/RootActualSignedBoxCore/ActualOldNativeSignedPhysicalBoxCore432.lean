import ActualOldNativeCoarseBoxMass432
import ActualOldNativeAffineSignedFaceEquiv432
import ActualOldNativeSignedNoiseRelativeChordCore432
import OriginalActualAffectedCoarseBoxPrice851

/-! Literal physical unsigned Box and boundary sets carried through the
actual signed face/stored bond bijections. Positive scalar absolute mass
is transferred by finite equivalence; no vector color identity or
recomputed raw Q is needed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualAffectedCoarseBoxPrice851
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open scoped BigOperators
variable {N M:ℕ+}
local instance rootSignedBoxNCore : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSignedBoxMCore : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
local notation "B"=>RegisteredBond M.val
local notation "H"=>ActualOldNativeAffineChannel432

def actualOldNativeSignedFineBox432 (L R:ℕ)(h:H)(q:C):Finset F:=
  (actualOldNativeRegisteredFineBox432 (N:=N) L R (actualOldNativeAffineRegisteredFaceEquiv432 h q)).map
    (actualOldNativeAffineRegisteredFaceEquiv432 (n:=N.val) h).symm.toEmbedding

def actualOldNativeSignedNoiseBox432(h:H)(q:C):Finset B:=
  (actualOldNativeCoarseBoundarySet432 (actualOldNativeAffineRegisteredFaceEquiv432 h q)).map
    (actualOldNativeAffineSignedStoredEquiv432 (n:=M.val) h).symm.toEmbedding

theorem actualOwnerPullbackMem432 {α β:Type}[DecidableEq α][DecidableEq β]
    (e:α≃β)(S:Finset β)(x:α):(x∈S.map e.symm.toEmbedding ↔ e x∈S):=by
  constructor
  · rintro hx
    obtain ⟨y,hy,he⟩:=Finset.mem_map.mp hx
    change e.symm y=x at he
    rw [←he,Equiv.apply_symm_apply]
    exact hy
  · intro hx
    exact Finset.mem_map.mpr ⟨e x,hx,e.symm_apply_apply x⟩

theorem actualOldNativeSignedFineBoxCoef432(L R:ℕ)(k:ℝ)(h:H)(p:F)(z:C×Fin 3):
    fineBoxCoef (actualOldNativeSignedFineBox432 L R h) k p z=
    actualOldNativeFineBoxCoef432 L R k (actualOldNativeAffineRegisteredFaceEquiv432 h p)
      (actualOldNativeAffineRegisteredFaceEquiv432 h z.1,z.2):=by
  classical
  simp [fineBoxCoef,actualOldNativeFineBoxCoef432,actualOldNativeSignedFineBox432,actualOwnerPullbackMem432]

theorem actualOldNativeSignedNoiseBoxCoef432(h:H)(b:B)(z:C×Fin 3):
    noiseBoxCoef (actualOldNativeSignedNoiseBox432 h) b z=
    actualOldNativeNoiseBoxCoef432 (actualOldNativeAffineSignedStoredEquiv432 h b)
      (actualOldNativeAffineRegisteredFaceEquiv432 h z.1,z.2):=by
  classical
  simp [noiseBoxCoef,actualOldNativeNoiseBoxCoef432,actualOldNativeSignedNoiseBox432,actualOwnerPullbackMem432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOwnerPullbackMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFineBoxCoef432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedNoiseBoxCoef432
