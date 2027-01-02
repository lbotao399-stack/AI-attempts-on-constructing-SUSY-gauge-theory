import ActualOldNativeBandTransportPathPrice432
import ActualOldNativeColorPathRowColPrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "Pth" => ActualOldNativeBandPath432

theorem actualOldNativeBandTransportRowPriceReindex432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i:Spin)(c:Fin 3):
    let E:=actualOldNativeBandTransport432 F U cut rm stride a
    actualOldNativeColorPathRowPrice432 E (i,c)=
      ∑'p:Pth,ENNReal.ofReal (∑j:Spin,∑d:Fin 3,E.weight i j p*‖E.coeff i j p c d‖):=by
  let E:=actualOldNativeBandTransport432 F U cut rm stride a
  let f:=fun (j:Spin)(d:Fin 3)(p:Pth)=>E.weight i j p*‖E.coeff i j p c d‖
  have hf j d p:0≤f j d p:=mul_nonneg (E.weight_nonneg i j p) (norm_nonneg _)
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'j:Spin×Fin 3,∑'p:Pth,ENNReal.ofReal (f j.1 j.2 p))=_
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm]
  calc
    _=(∑'d:Fin 3,∑'p:Pth,∑'j:Spin,ENNReal.ofReal (f j d p)):=by
      apply tsum_congr;intro d;exact ENNReal.tsum_comm
    _=(∑'p:Pth,∑'d:Fin 3,∑'j:Spin,ENNReal.ofReal (f j d p)):=ENNReal.tsum_comm
    _=(∑'p:Pth,∑'j:Spin,∑'d:Fin 3,ENNReal.ofReal (f j d p)):=by
      apply tsum_congr;intro p;exact ENNReal.tsum_comm
    _=_:=by
      simp only [tsum_fintype]
      apply tsum_congr
      intro p
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl;intro j _;rw [ENNReal.ofReal_sum_of_nonneg (fun d _=>hf j d p)]
      · intro j _;exact Finset.sum_nonneg (fun d _=>hf j d p)

theorem actualOldNativeBandTransportColPriceReindex432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (j:Spin)(d:Fin 3):
    let E:=actualOldNativeBandTransport432 F U cut rm stride a
    actualOldNativeColorPathColPrice432 E (j,d)=
      ∑'p:Pth,ENNReal.ofReal (∑i:Spin,∑c:Fin 3,E.weight i j p*‖E.coeff i j p c d‖):=by
  let E:=actualOldNativeBandTransport432 F U cut rm stride a
  let f:=fun (i:Spin)(c:Fin 3)(p:Pth)=>E.weight i j p*‖E.coeff i j p c d‖
  have hf i c p:0≤f i c p:=mul_nonneg (E.weight_nonneg i j p) (norm_nonneg _)
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'i:Spin×Fin 3,∑'p:Pth,ENNReal.ofReal (f i.1 i.2 p))=_
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm]
  calc
    _=(∑'c:Fin 3,∑'p:Pth,∑'i:Spin,ENNReal.ofReal (f i c p)):=by
      apply tsum_congr;intro c;exact ENNReal.tsum_comm
    _=(∑'p:Pth,∑'c:Fin 3,∑'i:Spin,ENNReal.ofReal (f i c p)):=ENNReal.tsum_comm
    _=(∑'p:Pth,∑'i:Spin,∑'c:Fin 3,ENNReal.ofReal (f i c p)):=by
      apply tsum_congr;intro p;exact ENNReal.tsum_comm
    _=_:=by
      simp only [tsum_fintype]
      apply tsum_congr
      intro p
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl;intro i _;rw [ENNReal.ofReal_sum_of_nonneg (fun c _=>hf i c p)]
      · intro i _;exact Finset.sum_nonneg (fun c _=>hf i c p)


theorem actualOldNativeBandTransportCompletePrice432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    let A:=actualOldNativeBandTransport432 F U cut rm stride a
    let B:=ENNReal.ofReal (3/24:ℝ)*(∑'p:Pth,ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F stride a p))
    (∀i,actualOldNativeColorPathRowPrice432 A i≤B)∧
    (∀j,actualOldNativeColorPathColPrice432 A j≤B):=by
  constructor
  · rintro ⟨i,c⟩
    rw [actualOldNativeBandTransportRowPriceReindex432]
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3/24)]
    exact ENNReal.ofReal_le_ofReal (actualOldNativeBandTransportPathRow432 F U cut rm stride a ha i p c)
  · rintro ⟨j,d⟩
    rw [actualOldNativeBandTransportColPriceReindex432]
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3/24)]
    exact ENNReal.ofReal_le_ofReal (actualOldNativeBandTransportPathCol432 F U cut rm stride a ha j p d)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportCompletePrice432
