import Step05ActualNativeBlochBlockOperator432
import Step05ActualNativeBlochPhysicalQuotientReceiver432

/-! Whole periodic block quotient floor: the constant is selected
solely from the fixed cell and ordered sample offsets before
the coarse period. DFT witnesses are reconstructed on that
period and exact Parseval cancels its card factor. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section

theorem rawTopNativeBlockQuotientUniform432 {D:Type}[Fintype D][Nonempty D]
    (L:ℕ)(hL:0<L)(offset:D→RawTopBlochCoord432):
    ∃B:ℝ,0<B∧∀(M:ℕ)[NeZero M](v:RawTopCoarseFourierSite432 M→RawTopBlochSlot432 L→ℂ),
      ∃q:RawTopCoarseFourierSite432 M→RawTopBlochCell432 L→ℂ,
        ∑y,∑i,‖v y i-rawTopNativeBlockGauge432 L hL offset q y i‖^2≤
          B*∑y,∑j,‖rawTopNativeBlockRead432 L hL offset v y j‖^2:=by
  obtain ⟨B,hB,hfloor⟩:=rawTopBlochQuotientEnergy432 L hL offset
  refine ⟨B,hB,?_⟩
  intro M hM v
  letI:NeZero M:=hM
  let P:=rawTopNativeBlockRead432 L hL offset v
  let G:=rawTopNativeBlockGauge432 (M:=M) L hL offset
  have hP:∀k:RawTopCoarseFourierSite432 M,
      rawTopCoarseSlotDFT432 P k=rawTopBlochPhysicalMatrix432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ)) offset*ᵥrawTopCoarseSlotDFT432 v k:=by
    intro k
    funext i
    rw [rawTopBlochPhysicalMatrixRead432]
    exact rawTopNativeBlockReadDFT432 L hL offset v k i
  have hG:∀(q:RawTopCoarseFourierSite432 M→RawTopBlochCell432 L→ℂ) k,
      rawTopCoarseSlotDFT432 (G q) k=rawTopBlochGaugeMatrix432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ)) offset*ᵥrawTopCoarseSlotDFT432 q k:=by
    intro q k
    rw [rawTopBlochGaugeMatrixRead432]
    funext i
    exact rawTopNativeBlockGaugeDFT432 L hL offset q k i
  choose q hq using fun k:RawTopCoarseFourierSite432 M=>hfloor (rawTopBlochMeshPhase432 k) (rawTopCoarseSlotDFT432 v k)
  let Q:=fun y i=>rawTopCoarseIDFT432 (fun k=>q k i) y
  have hQ(k:RawTopCoarseFourierSite432 M):rawTopCoarseSlotDFT432 Q k=q k:=by
    funext i;exact rawTopCoarseDFTIDFT432 (fun k=>q k i) k
  have hsum(k:RawTopCoarseFourierSite432 M):
      ∑i,‖rawTopCoarseDFT432 (fun y=>v y i-G Q y i) k‖^2≤B*∑j,‖rawTopCoarseDFT432 (fun y=>P y j) k‖^2:=by
    have hh:=hq k
    rw [←hP k,←hQ k,←hG Q k] at hh
    simp_rw [rawTopCoarseDFTSub432]
    exact hh
  have hs:=Finset.sum_le_sum (fun k (_:k∈(Finset.univ:Finset (RawTopCoarseFourierSite432 M)))=>hsum k)
  rw [←Finset.mul_sum,rawTopCoarseParsevalSlots432 (fun y i=>v y i-G Q y i),rawTopCoarseParsevalSlots432 P] at hs
  have hC:0<(Fintype.card (RawTopCoarseFourierSite432 M):ℝ):=by positivity
  refine ⟨Q,?_⟩
  apply le_of_mul_le_mul_left _ hC
  linarith only [hs]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeBlockQuotientUniform432
