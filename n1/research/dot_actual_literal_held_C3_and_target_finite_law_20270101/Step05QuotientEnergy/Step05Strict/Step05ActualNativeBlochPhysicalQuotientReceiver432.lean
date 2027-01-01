import Step05ActualNativeCoarseFourierEnergy432
import Step05ActualNativeBlochQuotientFloor432
import Step05ActualNativeBlochFourierTranslate432

/-! Fixed-cell quotient estimate returned to the entire physical
coarse torus by exact DFT, not an M-dependent bound. The actual
physical operators must be shown to diagonalize into the exact
centered cell reads; these equalities are explicit hypotheses. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
variable {M:ℕ}[NeZero M]

def rawTopCoarseSlotDFT432 {I:Type}(v:RawTopCoarseFourierSite432 M→I→ℂ)
    (k:RawTopCoarseFourierSite432 M)(i:I):ℂ:=
  rawTopCoarseDFT432 (fun x=>v x i) k

theorem rawTopNativePhysicalQuotientReceiver432 {D:Type}[Fintype D][Nonempty D](L:ℕ)(hL:0<L)(offset:D→RawTopBlochCoord432)
    (v:RawTopCoarseFourierSite432 M→RawTopBlochSlot432 L→ℂ)
    (P:RawTopCoarseFourierSite432 M→RawTopBlochPhysicalRow432 L→ℂ)
    (G:(RawTopCoarseFourierSite432 M→RawTopBlochCell432 L→ℂ)→RawTopCoarseFourierSite432 M→RawTopBlochSlot432 L→ℂ)
    (hP:∀k,rawTopCoarseSlotDFT432 P k=rawTopBlochPhysicalMatrix432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ)) offset*ᵥrawTopCoarseSlotDFT432 v k)
    (hG:∀q k,rawTopCoarseSlotDFT432 (G q) k=rawTopBlochGaugeMatrix432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ)) offset*ᵥrawTopCoarseSlotDFT432 q k):
    ∃B:ℝ,0<B∧∃q:RawTopCoarseFourierSite432 M→RawTopBlochCell432 L→ℂ,
      ∑y,∑i,‖v y i-G q y i‖^2≤ B*∑y,∑j,‖P y j‖^2:=by
  obtain ⟨B,hB,hfloor⟩:=rawTopBlochQuotientEnergy432 L hL offset
  choose q hq using fun k:RawTopCoarseFourierSite432 M=>hfloor (rawTopBlochMeshPhase432 k) (rawTopCoarseSlotDFT432 v k)
  let Q:=fun y i=>rawTopCoarseIDFT432 (fun k=>q k i) y
  have hQ(k:RawTopCoarseFourierSite432 M):rawTopCoarseSlotDFT432 Q k=q k:=by
    funext i
    exact rawTopCoarseDFTIDFT432 (fun k=>q k i) k
  have hsum(k:RawTopCoarseFourierSite432 M):
      ∑i,‖rawTopCoarseDFT432 (fun y=>v y i-G Q y i) k‖^2≤B*∑j,‖rawTopCoarseDFT432 (fun y=>P y j) k‖^2:=by
    have hh:=hq k
    rw [←hP k,←hQ k,←hG Q k] at hh
    simp_rw [rawTopCoarseDFTSub432]
    exact hh
  have hs:=Finset.sum_le_sum (fun k (_:k∈(Finset.univ:Finset (RawTopCoarseFourierSite432 M)))=>hsum k)
  rw [←Finset.mul_sum,rawTopCoarseParsevalSlots432 (fun y i=>v y i-G Q y i),rawTopCoarseParsevalSlots432 P] at hs
  have hC:0<(Fintype.card (RawTopCoarseFourierSite432 M):ℝ):=by positivity
  refine ⟨B,hB,Q,?_⟩
  apply le_of_mul_le_mul_left _ hC
  linarith only [hs]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalQuotientReceiver432
