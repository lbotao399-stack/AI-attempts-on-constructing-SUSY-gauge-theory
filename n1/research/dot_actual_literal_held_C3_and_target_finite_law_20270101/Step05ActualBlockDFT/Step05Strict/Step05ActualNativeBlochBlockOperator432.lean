import Step05ActualNativeBlochPhysicalMatrix432
import Step05ActualNativeBlochFourierTranslate432

/-! Fixed coarse-cell read operator using the exact quotient/residue
carry, centered draw offsets and true positive line of length L. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
variable {M:ℕ}[NeZero M]

def rawTopCoarseUnit432(j:Fin 4):RawTopCoarseFourierSite432 M:=Pi.single j 1

theorem rawTopCoarseUnitPhase432(k:RawTopCoarseFourierSite432 M)(j:Fin 4):
    rawTopCoarsePhase432 k (rawTopCoarseUnit432 j)=rawTopBlochMeshPhase432 k j:=by
  unfold rawTopCoarsePhase432 rawTopCoarseUnit432 rawTopBlochMeshPhase432
  simp [Pi.single_apply,Finset.sum_ite_eq',mul_ite,eq_comm]

def rawTopNativeBlockFine432(L:ℕ)(hL:0<L)(v:RawTopCoarseFourierSite432 M→RawTopBlochSlot432 L→ℂ)
    (x:RawTopBlochCoord432)(j:Fin 4)(y:RawTopCoarseFourierSite432 M):ℂ:=
  rawTopBlochShiftedCell432 L hL (fun y r=>v y (.inl (r,j))) x y

def rawTopNativeBlockLine432(L:ℕ)(hL:0<L)(v:RawTopCoarseFourierSite432 M→RawTopBlochSlot432 L→ℂ)
    (x:RawTopBlochCoord432)(j:Fin 4)(y:RawTopCoarseFourierSite432 M):ℂ:=
  ∑a:Fin L,rawTopNativeBlockFine432 L hL v (rawTopBlochShift432 x j a.val) j y

def rawTopNativeBlockRead432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(offset:D→RawTopBlochCoord432)
    (v:RawTopCoarseFourierSite432 M→RawTopBlochSlot432 L→ℂ)
    (y:RawTopCoarseFourierSite432 M)(i:RawTopBlochPhysicalRow432 L):ℂ:=
  match i with
  | .inl (r,j,k)=>
    let x:=rawTopBlochCellEmbed432 r
    rawTopNativeBlockFine432 L hL v x j y+
      rawTopNativeBlockFine432 L hL v (rawTopBlochShift432 x j 1) k y-
      rawTopNativeBlockFine432 L hL v (rawTopBlochShift432 x k 1) j y-
      rawTopNativeBlockFine432 L hL v x k y
  | .inr j=>v y (.inr ())-v (y+rawTopCoarseUnit432 j) (.inr ())+
    (Fintype.card D:ℂ)⁻¹*∑d:D,rawTopNativeBlockLine432 L hL v (offset d) j y

def rawTopNativeBlockGauge432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(offset:D→RawTopBlochCoord432)
    (q:RawTopCoarseFourierSite432 M→RawTopBlochCell432 L→ℂ)
    (y:RawTopCoarseFourierSite432 M)(i:RawTopBlochSlot432 L):ℂ:=
  match i with
  | .inl (r,j)=>q y r-rawTopBlochShiftedCell432 L hL q (rawTopBlochShift432 (rawTopBlochCellEmbed432 r) j 1) y
  | .inr _=>-(Fintype.card D:ℂ)⁻¹*∑d:D,rawTopBlochShiftedCell432 L hL q (offset d) y

theorem rawTopNativeBlockFineDFT432(L:ℕ)(hL:0<L)(v:RawTopCoarseFourierSite432 M→RawTopBlochSlot432 L→ℂ)
    (x:RawTopBlochCoord432)(j:Fin 4)(k:RawTopCoarseFourierSite432 M):
    rawTopCoarseDFT432 (rawTopNativeBlockFine432 L hL v x j) k=
      rawTopBlochFineLift432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ))
      (fun r j=>rawTopCoarseDFT432 (fun y=>v y (.inl (r,j))) k) x j:=by
  exact rawTopBlochShiftedCellDFT432 L hL (fun y r=>v y (.inl (r,j))) x k

theorem rawTopNativeBlockLineDFT432(L:ℕ)(hL:0<L)(v:RawTopCoarseFourierSite432 M→RawTopBlochSlot432 L→ℂ)
    (x:RawTopBlochCoord432)(j:Fin 4)(k:RawTopCoarseFourierSite432 M):
    rawTopCoarseDFT432 (rawTopNativeBlockLine432 L hL v x j) k=
      rawTopBlochLine432 (rawTopBlochFineLift432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ))
      (fun r j=>rawTopCoarseDFT432 (fun y=>v y (.inl (r,j))) k)) x j L:=by
  unfold rawTopNativeBlockLine432 rawTopBlochLine432
  rw [rawTopCoarseDFTSum432]
  simp_rw [rawTopNativeBlockFineDFT432]
  exact Fin.sum_univ_eq_sum_range (fun a:ℕ=>rawTopBlochFineLift432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ)) (fun r j=>rawTopCoarseDFT432 (fun y=>v y (.inl (r,j))) k) (rawTopBlochShift432 x j a) j) L

theorem rawTopNativeBlockReadDFT432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(offset:D→RawTopBlochCoord432)
    (v:RawTopCoarseFourierSite432 M→RawTopBlochSlot432 L→ℂ)(k:RawTopCoarseFourierSite432 M)(i:RawTopBlochPhysicalRow432 L):
    rawTopCoarseDFT432 (fun y=>rawTopNativeBlockRead432 L hL offset v y i) k=
      rawTopBlochPhysicalRead432 L hL (fun j=>(rawTopBlochMeshPhase432 k j:ℂ)) offset i
        (fun j=>rawTopCoarseDFT432 (fun y=>v y j) k):=by
  cases i with
  | inl r=>
    rcases r with ⟨r,i,j⟩
    unfold rawTopNativeBlockRead432 rawTopBlochPhysicalRead432 rawTopBlochCurlData432 rawTopBlochJointOfVector432
    dsimp only
    rw [rawTopCoarseDFTSub432,rawTopCoarseDFTSub432,rawTopCoarseDFTAdd432]
    rw [rawTopNativeBlockFineDFT432,rawTopNativeBlockFineDFT432,rawTopNativeBlockFineDFT432,rawTopNativeBlockFineDFT432]
  | inr j=>
    unfold rawTopNativeBlockRead432 rawTopBlochPhysicalRead432 rawTopBlochNoiseData432 rawTopBlochJointOfVector432
      rawTopBlochCenteredLine432
    rw [rawTopCoarseDFTAdd432,rawTopCoarseDFTSub432,rawTopCoarseDFTMul432,rawTopCoarseDFTSum432]
    rw [rawTopCoarseDFTShift432 (fun y=>v y (.inr ())) (rawTopCoarseUnit432 j) k,rawTopCoarseUnitPhase432]
    have hsum: (∑d:D,rawTopCoarseDFT432 (rawTopNativeBlockLine432 L hL v (offset d) j) k)=
      ∑d:D,rawTopBlochLine432 (rawTopBlochFineLift432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ)) (fun r j=>rawTopCoarseDFT432 (fun y=>v y (.inl (r,j))) k)) (offset d) j L:=by
      apply Finset.sum_congr rfl
      intro d _
      exact rawTopNativeBlockLineDFT432 L hL v (offset d) j k
    rw [hsum]
    ring

theorem rawTopNativeBlockGaugeDFT432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(offset:D→RawTopBlochCoord432)
    (q:RawTopCoarseFourierSite432 M→RawTopBlochCell432 L→ℂ)(k:RawTopCoarseFourierSite432 M)(i:RawTopBlochSlot432 L):
    rawTopCoarseDFT432 (fun y=>rawTopNativeBlockGauge432 L hL offset q y i) k=
      rawTopBlochVectorOfJoint432 L (rawTopBlochGaugeData432 L hL (fun j=>(rawTopBlochMeshPhase432 k j:ℂ)) offset
        (fun r=>rawTopCoarseDFT432 (fun y=>q y r) k)) i:=by
  cases i with
  | inl r=>
    rcases r with ⟨r,j⟩
    unfold rawTopNativeBlockGauge432 rawTopBlochVectorOfJoint432 rawTopBlochGaugeData432
    simp_rw [rawTopCoarseDFTSub432,rawTopBlochShiftedCellDFT432]
  | inr r=>
    unfold rawTopNativeBlockGauge432 rawTopBlochVectorOfJoint432 rawTopBlochGaugeData432 rawTopBlochSampleMean432
    simp_rw [rawTopCoarseDFTMul432,rawTopCoarseDFTSum432,rawTopBlochShiftedCellDFT432]
    ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeBlockReadDFT432
#print axioms Step17Source.Occupied.Marked.rawTopNativeBlockGaugeDFT432
