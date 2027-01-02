import ActualOldNativeCoarseBandCommonEnvelopes432
import ActualOldNativeColorPathRowColPrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
theorem actualOldNativeFullColorTsumReindex432{I P:Type}[Fintype I]
    (f:I→Fin 3→P→ℝ)(hf:∀i d p,0≤f i d p):
    (∑'j:I×Fin 3,∑'p:P,ENNReal.ofReal (f j.1 j.2 p))=
      ∑'p:P,ENNReal.ofReal (∑j:I,∑d:Fin 3,f j d p):=by
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm]
  calc
    _=(∑'d:Fin 3,∑'p:P,∑'j:I,ENNReal.ofReal (f j d p)):=by
      apply tsum_congr;intro d;exact ENNReal.tsum_comm
    _=(∑'p:P,∑'d:Fin 3,∑'j:I,ENNReal.ofReal (f j d p)):=ENNReal.tsum_comm
    _=(∑'p:P,∑'j:I,∑'d:Fin 3,ENNReal.ofReal (f j d p)):=by
      apply tsum_congr;intro p;exact ENNReal.tsum_comm
    _=_:=by
      simp only [tsum_fintype]
      apply tsum_congr
      intro p
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl;intro j _;rw [ENNReal.ofReal_sum_of_nonneg (fun d _=>hf j d p)]
      · intro j _;exact Finset.sum_nonneg (fun d _=>hf j d p)
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
section
local notation "Pth" => ActualOldNativeBandPath432
theorem actualOldNativeBandTransportCommonRowReindex432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(Kprice:ℝ)(hK:0≤Kprice)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i:Spin)(c:Fin 3):
    let E:=(actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride a).bank
    actualOldNativeColorPathRowPrice432 E (i,c)=
      ∑'p:Pth,ENNReal.ofReal (∑j:Spin,∑d:Fin 3,E.weight i j p*‖E.coeff i j p c d‖):=by
  let E:=(actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride a).bank
  let f:=fun (j:Spin)(d:Fin 3)(p:Pth)=>E.weight i j p*‖E.coeff i j p c d‖
  have hf j d p:0≤f j d p:=mul_nonneg (E.weight_nonneg i j p) (norm_nonneg _)
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'j:Spin×Fin 3,∑'p:Pth,ENNReal.ofReal (f j.1 j.2 p))=_
  exact actualOldNativeFullColorTsumReindex432 f hf


theorem actualOldNativeBandTransportCommonColReindex432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(Kprice:ℝ)(hK:0≤Kprice)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (j:Spin)(d:Fin 3):
    let E:=(actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride a).bank
    actualOldNativeColorPathColPrice432 E (j,d)=
      ∑'p:Pth,ENNReal.ofReal (∑i:Spin,∑c:Fin 3,E.weight i j p*‖E.coeff i j p c d‖):=by
  let E:=(actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride a).bank
  let f:=fun (i:Spin)(c:Fin 3)(p:Pth)=>E.weight i j p*‖E.coeff i j p c d‖
  have hf i c p:0≤f i c p:=mul_nonneg (E.weight_nonneg i j p) (norm_nonneg _)
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'i:Spin×Fin 3,∑'p:Pth,ENNReal.ofReal (f i.1 i.2 p))=_
  exact actualOldNativeFullColorTsumReindex432 f hf


end
section
local notation "Pth"=>ActualOldNativeTwoBandPaths432×Fin 4
theorem actualOldNativeBandErrorCommonRowReindex432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K ηprice Kprice:ℝ)(hη:0<ηprice)(hK:0<Kprice)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i:Spin)(c:Fin 3):
    let E:=(actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a).bank
    actualOldNativeColorPathRowPrice432 E (i,c)=
      ∑'p:Pth,ENNReal.ofReal (∑j:Spin,∑d:Fin 3,E.weight i j p*‖E.coeff i j p c d‖):=by
  let E:=(actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a).bank
  let f:=fun (j:Spin)(d:Fin 3)(p:Pth)=>E.weight i j p*‖E.coeff i j p c d‖
  have hf j d p:0≤f j d p:=mul_nonneg (E.weight_nonneg i j p) (norm_nonneg _)
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'j:Spin×Fin 3,∑'p:Pth,ENNReal.ofReal (f j.1 j.2 p))=_
  exact actualOldNativeFullColorTsumReindex432 f hf


theorem actualOldNativeBandErrorCommonColReindex432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K ηprice Kprice:ℝ)(hη:0<ηprice)(hK:0<Kprice)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (j:Spin)(d:Fin 3):
    let E:=(actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a).bank
    actualOldNativeColorPathColPrice432 E (j,d)=
      ∑'p:Pth,ENNReal.ofReal (∑i:Spin,∑c:Fin 3,E.weight i j p*‖E.coeff i j p c d‖):=by
  let E:=(actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a).bank
  let f:=fun (i:Spin)(c:Fin 3)(p:Pth)=>E.weight i j p*‖E.coeff i j p c d‖
  have hf i c p:0≤f i c p:=mul_nonneg (E.weight_nonneg i j p) (norm_nonneg _)
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'i:Spin×Fin 3,∑'p:Pth,ENNReal.ofReal (f i.1 i.2 p))=_
  exact actualOldNativeFullColorTsumReindex432 f hf


end
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportCommonRowReindex432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportCommonColReindex432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorCommonRowReindex432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorCommonColReindex432
