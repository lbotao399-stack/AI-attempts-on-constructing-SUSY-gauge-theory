import Step05ActualFirstIdentityRawTiledBoxPhysical432
import Step05ActualFirstSignedPhysicalBoxLiveOwner432
import ActualOldSignedPhysicalBoxReindex432

/-! Transport original identity physical first Box into the
same actual signed channel. No signed predictor re-evaluation,
no enlarged synthetic numerical Box, and no signed parent
equivariance claim. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualAffectedCoarseBoxPrice851
open scoped BigOperators
variable (N M:ℕ+)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=RegisteredFirstComplement N M)
variable (h:ActualFirstSignedChannel432)
local notation "ef" => actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h
local notation "ec" => actualOldSignedNativeFaceEquiv432 cutOut h
local notation "eb" => actualFirstSignedNoiseNativeEquiv432 M cutOut h

def actualFirstSignedIdentityFineBox432 (box:C→Finset RF)(q:C):Finset RF:=
  (box (ec q)).map ef.symm.toEmbedding

def actualFirstSignedIdentityNoiseBox432 (bd:C→Finset RB)(q:C):Finset RB:=
  (bd (ec q)).map eb.symm.toEmbedding

theorem actualFirstSignedIdentityFineBoxMem432 (box:C→Finset RF)(q:C)(p:RF):
    p∈actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h box q↔ef p∈box (ec q):=by
  simp [actualFirstSignedIdentityFineBox432]

theorem actualFirstSignedIdentityNoiseBoxMem432 (bd:C→Finset RB)(q:C)(b:RB):
    b∈actualFirstSignedIdentityNoiseBox432 M cutOut h bd q↔eb b∈bd (ec q):=by
  simp [actualFirstSignedIdentityNoiseBox432]

theorem actualFirstSignedIdentityBoxTransport432
    (X0 Xh:I)(box:C→Finset RF)(bd:C→Finset RB)(k:ℝ)
    (hFine:∀p,chord (Xh.fineGroup p)=chord (X0.fineGroup (ef p)))
    (hCoarse:∀q,chord (Xh.coarseGroup q)=chord (X0.coarseGroup (ec q)))
    (hNoise:∀b,chord (Xh.noiseGroup b)=chord (X0.noiseGroup (eb b)))
    (z:C×Fin 3)
    (hBox:chord (X0.coarseGroup (ec z.1))≤
      fineBoxValue X0 box k (ec z.1,z.2)+noiseBoxValue X0 bd (ec z.1,z.2)):
    chord (Xh.coarseGroup z.1)≤
      fineBoxValue Xh (actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h box) k z+
      noiseBoxValue Xh (actualFirstSignedIdentityNoiseBox432 M cutOut h bd) z:=by
  have hf:fineBoxValue Xh (actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h box) k z=
      fineBoxValue X0 box k (ec z.1,z.2):=by
    simp [fineBoxValue,actualFirstSignedIdentityFineBox432,Finset.sum_map,hFine]
  have hn:noiseBoxValue Xh (actualFirstSignedIdentityNoiseBox432 M cutOut h bd) z=
      noiseBoxValue X0 bd (ec z.1,z.2):=by
    simp [noiseBoxValue,actualFirstSignedIdentityNoiseBox432,Finset.sum_map,hNoise]
  rw [hCoarse,hf,hn]
  exact hBox

theorem actualFirstSignedIdentityFineBoxRow432
    (box:C→Finset RF)(k:ℝ)(z:C×Fin 3):
    ∑p:RF,|fineBoxCoef (actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h box) k p z|=
      ∑p:RF,|fineBoxCoef box k p (ec z.1,z.2)|:=by
  simp only [fineBoxCoef,actualFirstSignedIdentityFineBoxMem432]
  exact ef.sum_comp _

theorem actualFirstSignedIdentityFineBoxColumn432
    (box:C→Finset RF)(k:ℝ)(p:RF):
    ∑z:C×Fin 3,|fineBoxCoef (actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h box) k p z|=
      ∑z:C×Fin 3,|fineBoxCoef box k (ef p) z|:=by
  simp only [fineBoxCoef,actualFirstSignedIdentityFineBoxMem432]
  exact (Equiv.prodCongr ec (Equiv.refl (Fin 3))).sum_comp _

theorem actualFirstSignedIdentityNoiseBoxRow432
    (bd:C→Finset RB)(z:C×Fin 3):
    ∑b:RB,|noiseBoxCoef (actualFirstSignedIdentityNoiseBox432 M cutOut h bd) b z|=
      ∑b:RB,|noiseBoxCoef bd b (ec z.1,z.2)|:=by
  simp only [noiseBoxCoef,actualFirstSignedIdentityNoiseBoxMem432]
  exact eb.sum_comp _

theorem actualFirstSignedIdentityNoiseBoxColumn432
    (bd:C→Finset RB)(b:RB):
    ∑z:C×Fin 3,|noiseBoxCoef (actualFirstSignedIdentityNoiseBox432 M cutOut h bd) b z|=
      ∑z:C×Fin 3,|noiseBoxCoef bd (eb b) z|:=by
  simp only [noiseBoxCoef,actualFirstSignedIdentityNoiseBoxMem432]
  exact (Equiv.prodCongr ec (Equiv.refl (Fin 3))).sum_comp _

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedIdentityBoxTransport432
