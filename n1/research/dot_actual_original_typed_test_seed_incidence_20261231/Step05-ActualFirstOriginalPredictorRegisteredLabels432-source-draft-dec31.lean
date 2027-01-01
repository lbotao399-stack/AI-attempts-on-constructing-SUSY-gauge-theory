import Step05ActualFirstOriginalPredictorRectangleFaces432
import ActualPhysicalRowMatrixRegistration432
import ActualComparisonHybridRegionComponents432

/-! The actual registered first physical Input has literally one
positive face per unordered pair and one stored positive bond. No
independent test labels or synthetic fixture. Native↔Paper MID
cut equivalence transports the same possible C and retains negatives. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualReplicaPlaquette851

def actualRegisteredFaceAt432 {n:ℕ}(x:Site n)(i j:Fin 4)(h:i≠j):
    RegisteredFace n:=
  (x,⟨{i,j},by simp [h]⟩)

theorem actualRegisteredFaceAt_axes432 {n:ℕ}(x:Site n)(i j:Fin 4)(h:i≠j):
    (orderedFaceAxis (actualRegisteredFaceAt432 x i j h).2 0=i ∧
      orderedFaceAxis (actualRegisteredFaceAt432 x i j h).2 1=j)∨
    (orderedFaceAxis (actualRegisteredFaceAt432 x i j h).2 0=j ∧
      orderedFaceAxis (actualRegisteredFaceAt432 x i j h).2 1=i):=by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

variable (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (U Ubar:Config (N*2).val)(W:Config M.val)
    (Q:RegisteredBond M.val→SU2)(R:ℕ)
local notation "X" => registeredFirstInput N M h s step v cutFine cutN U Ubar W Q R

/-- Every literal four-tile physical face has its actual registered
positive source label. The source is F on 2N; not a MID label. -/
theorem actualRegisteredPredictorFineTile432
    (V:Finset PredictorLift432)(x:PredictorLift432)(i j:Fin 4)
    (hFace:actualPredictorLiftFaceInside432 V x i j)(a b:Fin 2):
    ∃p∈actualOriginalPredictorFineRectangleCutTests432 N X cutN cutFine V,
      toNativeSite (X.fx p)=actualPredictorHardTilePhysical432 N cutN cutFine x i j a b:=by
  let base:=actualPredictorHardTilePhysical432 N cutN cutFine x i j a b
  let p:=actualRegisteredFaceAt432 (fromNativeSite base) i j hFace.1
  have hb:toNativeSite (X.fx p)=base:=by
    funext k
    exact fromNativeSiteCoord base k
  have ha:=actualRegisteredFaceAt_axes432 (fromNativeSite base) i j hFace.1
  exact ⟨p,actualOriginalPredictorFineRectangleCutTest_mem432 N X cutN cutFine V x i j hFace
    a b p ha hb,hb⟩

/-- Every actual coarse nondegenerate face in original registered
coarse stencil has its literal original positive C label. -/
theorem actualRegisteredPredictorCoarseFace432
    (V:Finset PredictorLift432)(x:PredictorLift432)(i j:Fin 4)
    (hFace:actualPredictorLiftFaceInside432 V x i j):
    ∃p∈actualOriginalPredictorCoarseRectangleTests432 X V,
      toNativeSite (X.cx p)=actualPredictorLiftPhysical432 M.val x:=by
  let base:=actualPredictorLiftPhysical432 M.val x
  let p:=actualRegisteredFaceAt432 (fromNativeSite base) i j hFace.1
  have hb:toNativeSite (X.cx p)=base:=by
    funext k
    exact fromNativeSiteCoord base k
  have ha:=actualRegisteredFaceAt_axes432 (fromNativeSite base) i j hFace.1
  exact ⟨p,actualOriginalPredictorCoarseRectangleTest_mem432 X V x i j
    hFace p hb ha,hb⟩

theorem actualRegisteredPredictorNoise432 (B:Finset (Link M.val))(b:Link M.val)(hb:b∈B):
    b∈actualOriginalPredictorNoiseTests432 X B:=
  actualOriginalPredictorNoiseTests_mem432 X B b hb

/-- Native physical MID stored link equivalence on the exact cut.
Map, not arbitrary image coercion: same direction, invertible site. -/
def actualNativeMidStoredPaperEquiv432 (cut:Paper.Lattice N):
    Link N.val≃ActualMidStoredLink432 N:=
  Equiv.prodCongr (siteEquiv N cut) (Equiv.refl _)

def actualPossiblePaperChanged432 (cut:Paper.Lattice N)(C:Finset (Link N.val)):
    Finset (ActualMidStoredLink432 N):=
  C.map (actualNativeMidStoredPaperEquiv432 N cut).toEmbedding

theorem actualPossiblePaperChanged_mem432 (cut:Paper.Lattice N)
    (C:Finset (Link N.val))(e:Link N.val):
    actualNativeMidStoredPaperEquiv432 N cut e∈actualPossiblePaperChanged432 N cut C↔e∈C:=by
  simp [actualPossiblePaperChanged432]

/-- Literal same original chronological priority can read this mapped
declared C, including negative membership at unchanged links.
No priority is selected here. -/
theorem actualPossiblePaperRegion_none432 (cut:Paper.Lattice N)
    (C:Finset (Link N.val)){k:ℕ}
    (order:(actualMidChangedRegionGraph432
          (actualPossiblePaperChanged432 N cut C)).ConnectedComponent≃Fin k)
    (e:Link N.val):
    actualMidRegionOf432 (actualPossiblePaperChanged432 N cut C) order
      (actualNativeMidStoredPaperEquiv432 N cut e)=none↔e∉C:=by
  rw [actualMidRegionOf_none432]
  exact not_congr (actualPossiblePaperChanged_mem432 N cut C e)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRegisteredPredictorFineTile432
#print axioms Step17Source.Occupied.Marked.actualPossiblePaperRegion_none432
