import ActualOldRegisteredSelectorStructuralReads432

/-! Literal original six-row raw evaluator physical read dispatcher.
Separate original field roles U, copied Ubar, held V and raw
predictor key until the genuine selected graph reconnection.
Structural potential is endpoint/cut existence (zero-length
diagonal path may read no transport, but still contributes).
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "F" => RegisteredFace n
local notation "B" => RegisteredBond m
local notation "C" => RegisteredFace m
local notation "K" => RegisteredComplement m

def actualOldSameLevelPossible432(R:ℕ)(x y:Site n):Prop:=
  ∃u:Fin 4→Fin (2*R+1),let p:=canonicalRoute (boundedLiftVector R u)
     p.length≤R ∧ endSigned x p=y

def actualOldMixedPossible432(step:ActualOrdinaryHistoryStep)(R:ℕ)(x:Site n)(y:Site m):Prop:=
  ∃u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
    registeredCellHit (nativeCenteredParent step.L x) z y ∧
      (canonicalRoute (registeredMixedDisplacement step.L r z)).length≤R

structure ActualOldRawEnergyReadPacket432 (n m:ℕ) where
  raw:Finset (Link n)
  copied:Finset (Link n)
  coarse:Finset (Link m)
  predictor:Finset (Link m)

def actualOldReadEmpty432:ActualOldRawEnergyReadPacket432 n m:=⟨∅,∅,∅,∅⟩

def actualOldReadUnion432(A B:ActualOldRawEnergyReadPacket432 n m):ActualOldRawEnergyReadPacket432 n m:=
  ⟨A.raw∪B.raw,A.copied∪B.copied,A.coarse∪B.coarse,A.predictor∪B.predictor⟩

def actualOldReadBiUnion432{I:Type}(s:Finset I)(P:I→ActualOldRawEnergyReadPacket432 n m):
    ActualOldRawEnergyReadPacket432 n m:=
  ⟨s.biUnion (fun i=>(P i).raw),s.biUnion (fun i=>(P i).copied),
   s.biUnion (fun i=>(P i).coarse),s.biUnion (fun i=>(P i).predictor)⟩

local infixl:65 " ∪ᵣ " => actualOldReadUnion432

def actualOldRawFacePacket432(p:F):ActualOldRawEnergyReadPacket432 n m:=
  ⟨actualOldRegisteredFaceReads432 p,∅,∅,∅⟩
def actualOldCoarseFacePacket432(p:C):ActualOldRawEnergyReadPacket432 n m:=
  ⟨∅,∅,actualOldRegisteredFaceReads432 p,∅⟩
def actualOldNoisePacket432(b:B):ActualOldRawEnergyReadPacket432 n m:=
  ⟨∅,∅,{b},{b}⟩

def actualOldFineERead432(R:ℕ)(p:FC F):ActualOldRawEnergyReadPacket432 n m:=by
  classical
  exact if p.2.1=0 then actualOldRawFacePacket432 p.1 else
    actualOldReadBiUnion432 (Finset.univ.filter (fun q:F=>actualOldSameLevelPossible432 R p.1.1 q.1))
      (fun q=>⟨actualOldSameLevelEntryReads432 R p.1.1 q.1∪actualOldRegisteredFaceReads432 q,∅,∅,∅⟩)

def actualOldCoarseERead432(Rout:ℕ)(p:CC C):ActualOldRawEnergyReadPacket432 n m:=by
  classical
  exact if p.2.1=0 then actualOldCoarseFacePacket432 p.1 else
    actualOldReadBiUnion432 (Finset.univ.filter (fun q:C=>actualOldSameLevelPossible432 Rout p.1.1 q.1))
      (fun q=>⟨∅,∅,actualOldSameLevelEntryReads432 Rout p.1.1 q.1∪actualOldRegisteredFaceReads432 q,∅⟩)

def actualOldCarryRead432(Rout:ℕ)(tc rsel:ℝ)(q:CC C):ActualOldRawEnergyReadPacket432 n m:=
  actualOldCoarseERead432 Rout q ∪ᵣ
    (if q.2.1=0 then actualOldCoarseFacePacket432 q.1 else
      ⟨∅,∅,actualOldSelectorTestReads432 tc rsel q.1,∅⟩)

def actualOldMStructural432(step:ActualOrdinaryHistoryStep)(R:ℕ)(a:InputRow F B)(q:CC C):Prop:=
  match a with
  | .inl p=>actualOldMixedPossible432 step R p.1.1 q.1.1
  | .inr b=>actualOldSameLevelPossible432 (R/step.L) b.1.1 q.1.1

def actualOldMRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(a:InputRow F B)(q:CC C):
    ActualOldRawEnergyReadPacket432 n m:=
  match a with
  | .inl p=>⟨∅,actualOldMixedEntryReads432 step R p.1.1 q.1.1,∅,∅⟩
  | .inr b=>⟨∅,∅,actualOldSameLevelEntryReads432 (R/step.L) b.1.1 q.1.1,∅⟩

def actualOldNStructural432(step:ActualOrdinaryHistoryStep)(R:ℕ)(k:K)(q:CC C):Prop:=
  actualOldSameLevelPossible432 (R/step.L) k.1 q.1.1

def actualOldNRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(k:K)(q:CC C):
    ActualOldRawEnergyReadPacket432 n m:=
  ⟨∅,∅,actualOldSameLevelEntryReads432 (R/step.L) k.1 q.1.1,∅⟩

def actualOldEAllRead432(R:ℕ)(a:InputRow F B):ActualOldRawEnergyReadPacket432 n m:=
  match a with
  | .inl p=>actualOldFineERead432 R p
  | .inr b=>actualOldNoisePacket432 b.1

def actualOldPullRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(tc rsel:ℝ)(a:InputRow F B):
    ActualOldRawEnergyReadPacket432 n m:=by
  classical
  exact actualOldReadBiUnion432 (Finset.univ.filter (actualOldMStructural432 step R a))
    (fun q=>actualOldMRead432 step R a q ∪ᵣ actualOldCarryRead432 (R/step.L) tc rsel q)

def actualOldComplRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(tc rsel:ℝ)(k:K):
    ActualOldRawEnergyReadPacket432 n m:=by
  classical
  exact actualOldReadBiUnion432 (Finset.univ.filter (actualOldNStructural432 step R k))
    (fun q=>actualOldNRead432 step R k q ∪ᵣ actualOldCarryRead432 (R/step.L) tc rsel q)

def actualOldFineEnergyRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(t tc rsel:ℝ)(p:F):
    ActualOldRawEnergyReadPacket432 n m:=
  actualOldRawFacePacket432 p ∪ᵣ ⟨actualOldSelectorTestReads432 t rsel p,∅,∅,∅⟩ ∪ᵣ
    actualOldReadBiUnion432 (Finset.univ:Finset (Fin 2×Fin 3))
      (fun u=>actualOldFineERead432 R (p,u.1,u.2) ∪ᵣ actualOldPullRead432 step R tc rsel (.inl (p,u.1,u.2)))

def actualOldNoiseEnergyRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(tc rsel:ℝ)(b:B):
    ActualOldRawEnergyReadPacket432 n m:=
  actualOldNoisePacket432 b ∪ᵣ actualOldReadBiUnion432 (Finset.univ:Finset (Fin 3))
    (fun c=>actualOldPullRead432 step R tc rsel (.inr (b,c)))

def actualOldCoarseEnergyRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(tc rsel:ℝ)(p:C):
    ActualOldRawEnergyReadPacket432 n m:=
  actualOldCoarseFacePacket432 p ∪ᵣ ⟨∅,∅,actualOldSelectorTestReads432 tc rsel p,∅⟩ ∪ᵣ
    actualOldReadBiUnion432 (Finset.univ:Finset (Fin 2×Fin 3))
      (fun u=>actualOldCoarseERead432 (R/step.L) (p,u.1,u.2) ∪ᵣ
        actualOldCarryRead432 (R/step.L) tc rsel (p,u.1,u.2))

def actualOldMismatchEnergyRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(tc rsel:ℝ)(p:C):
    ActualOldRawEnergyReadPacket432 n m:=by
  classical
  exact actualOldReadBiUnion432 (Finset.univ:Finset (Fin 2×Fin 3)) (fun u=>
    let q:CC C:=(p,u.1,u.2)
    actualOldCarryRead432 (R/step.L) tc rsel q ∪ᵣ actualOldCoarseERead432 (R/step.L) q ∪ᵣ
    actualOldReadBiUnion432 (Finset.univ.filter (fun a:InputRow F B=>actualOldMStructural432 step R a q))
      (fun a=>actualOldMRead432 step R a q ∪ᵣ actualOldEAllRead432 R a))

def actualOldDefectEnergyRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(tc rsel:ℝ)(p:C):
    ActualOldRawEnergyReadPacket432 n m:=by
  classical
  exact actualOldReadBiUnion432 (Finset.univ:Finset (Fin 2×Fin 3)) (fun u=>
    let q:CC C:=(p,u.1,u.2)
    actualOldCarryRead432 (R/step.L) tc rsel q ∪ᵣ
      actualOldReadBiUnion432 (Finset.univ.filter (fun a:InputRow F B=>actualOldMStructural432 step R a q))
        (fun a=>actualOldMRead432 step R a q ∪ᵣ actualOldPullRead432 step R tc rsel a) ∪ᵣ
      actualOldReadBiUnion432 (Finset.univ.filter (fun k:K=>actualOldNStructural432 step R k q))
        (fun k=>actualOldNRead432 step R k q ∪ᵣ actualOldComplRead432 step R tc rsel k))

inductive ActualOldSixEnergyKey432 (n m:ℕ)
  | fine (p:RegisteredFace n)
  | noise (b:RegisteredBond m)
  | coarse (p:RegisteredFace m)
  | mismatch (p:RegisteredFace m)
  | complement (k:RegisteredComplement m)
  | defect (p:RegisteredFace m)

def actualOldSixEnergyStructuralRead432(step:ActualOrdinaryHistoryStep)(R:ℕ)(t tc rsel:ℝ)
    (key:ActualOldSixEnergyKey432 n m):ActualOldRawEnergyReadPacket432 n m:=
  match key with
  | .fine p=>actualOldFineEnergyRead432 step R t tc rsel p
  | .noise b=>actualOldNoiseEnergyRead432 step R tc rsel b
  | .coarse p=>actualOldCoarseEnergyRead432 step R tc rsel p
  | .mismatch p=>actualOldMismatchEnergyRead432 step R tc rsel p
  | .complement k=>actualOldComplRead432 step R tc rsel k
  | .defect p=>actualOldDefectEnergyRead432 step R tc rsel p

end
end Step17Source.Occupied.Marked
