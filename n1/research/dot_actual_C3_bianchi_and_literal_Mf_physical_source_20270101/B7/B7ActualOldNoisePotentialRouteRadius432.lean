import B7ActualOldFinePotentialRouteRadius432
import ActualOrdinaryA0NativeStationaryRectanglePathRead432
import ActualFirstRecordMIDReadRootPaths432

/-! Actual noise derivative potential uses the original
complete two-frame all-order and connector read roster.
Actual original complete root-prefix donor gives path lengths
from the true shared stationary rectangle lift (not arbitrary T).
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (2*N.val):=⟨by positivity⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "H"=>ActualFirstSignedChannel432
local notation "P"=>actualA0NativeStationaryPatchRadius432 step

/-- Actual shared site tables use the true admitted stationary
rectangle lift. The original root/member construction fixes
all paths; arbitrary T.lift does not imply this bound. -/
variable (hLift:∀(h:H)(x:I)(i:Fin 4),|(T.sites h).lift x i|≤(P:ℤ))

theorem actualOldActualOrderedLiftRouteLength432(σ:FrameOrder)(z:LiftVector):
    (actualOrderedLiftRoute σ z).length=∑i:Fin 4,(z i).natAbs:=by
  unfold actualOrderedLiftRoute axisRoute
  simp only [List.length_append,List.length_replicate]
  calc
    _=∑i:Fin 4,(z (σ i)).natAbs:=by rw [Fin.sum_univ_four]
    _=_:=Equiv.sum_comp σ (fun i=>(z i).natAbs)

/-- Actual complete DQ root path cap: use the existing exact
root-prefix construction from ActualFirstRecordMIDReadRootPaths432
on this native SINGLE N record (no hard-half rebind).
Canonical and preliminary lengths ≤4P, pair ≤8P, two exact L
connector pieces, total ≤16P+2L. -/
theorem actualOldNoisePotentialRootPathCap432(h:H)(b:Link M.val):
    actualFirstRecordMIDReadPathCap432 (T.bond h b)≤16*P+2*step.L:=by
  let D:=T.bond h b
  have hb:∀x:I,∀i:Fin 4,|D.lift x i|≤(P:ℤ):=hLift h
  have hs:∀x:I,(canonicalRoute (D.lift x)).length≤4*P:=by
    intro x
    rw [canonicalRoute_length]
    calc
      _≤∑i:Fin 4,P:=Finset.sum_le_sum (fun i _=>by exact_mod_cast (hb x i))
      _=_:=by simp
  have hp:∀x:I,∀o:FrameOrder,(actualOrderedLiftRoute o (D.lift x)).length≤4*P:=by
    intro x o
    rw [actualOldActualOrderedLiftRouteLength432,←canonicalRoute_length]
    exact hs x
  have hpair:∀x y:I,∀o:FrameOrder,
      (actualOrderedLiftRoute o (D.lift y-D.lift x)).length≤8*P:=by
    intro x y o
    rw [actualOldActualOrderedLiftRouteLength432]
    calc
      _≤∑i:Fin 4,2*P:=Finset.sum_le_sum (fun i _=>by
        have hx:=abs_le.mp (hb x i)
        have hy:=abs_le.mp (hb y i)
        change (D.lift y i-D.lift x i).natAbs≤2*P
        omega)
      _=_:=by simp;nlinarith
  have hc:actualFirstRecordCanonicalMax432 D≤4*P:=Finset.sup_le (fun x _=>hs x)
  have hpr:actualFirstRecordPrelimMax432 D≤4*P:=Finset.sup_le (fun p _=>hp p.1 p.2)
  have hpa:actualFirstRecordPairMax432 D≤8*P:=Finset.sup_le (fun p _=>hpair p.1 p.2.1 p.2.2)
  change actualFirstRecordMIDReadPathCap432 D≤_
  unfold actualFirstRecordMIDReadPathCap432
  omega

theorem actualOldNoisePotentialReferenceRadius432(h:H)(b:Link M.val)(e:Link N.val)
    (he:e∈T.referenceDQReads h b):
    nativeSupDist (toNativeSite (T.bond h b).rootL) (toNativeSite e.1)≤16*P+2*step.L:=by
  let D:=T.bond h b
  obtain ⟨p,hp,heq⟩:=actualFirstRecordCompleteMIDReadPrefix432 D e he
  rw [←heq]
  exact (actualOldNativeEndRouteRadius432 D.rootL p).trans
    (hp.trans (actualOldNoisePotentialRootPathCap432 T hLift h b))

theorem actualOldNoisePotentialPhysicalDiameter432(h:H)(b:Link M.val)(e q:Link N.val)
    (he:e∈T.physicalDQReads h b)(hq:q∈T.physicalDQReads h b):
    nativeSupDist (actualOldOrdinaryMidpoint432 N e) (actualOldOrdinaryMidpoint432 N q)≤
      4*(16*P+2*step.L)+1:=by
  classical
  obtain ⟨e0,he0,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨q0,hq0,rfl⟩:=Finset.mem_image.mp hq
  rw [actualOldSignedPhysicalMidpointDist432]
  have h1:=actualOldNoisePotentialReferenceRadius432 T hLift h b e0 he0
  have h2:=actualOldNoisePotentialReferenceRadius432 T hLift h b q0 hq0
  have ht:=nativeSupTriangle (toNativeSite e0.1) (toNativeSite (T.bond h b).rootL) (toNativeSite q0.1)
  rw [nativeSupSymm (toNativeSite e0.1) (toNativeSite (T.bond h b).rootL)] at ht
  have hb:nativeSupDist (toNativeSite e0.1) (toNativeSite q0.1)≤2*(16*P+2*step.L):=by omega
  exact (actualOldMidpointRadiusFromBase432 e0 q0 _ hb).trans (by omega)
end
end Step17Source.Occupied.Marked
