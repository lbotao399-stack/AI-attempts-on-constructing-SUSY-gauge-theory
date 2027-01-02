import ActualOldNativeBandErrorCompleteRows432
import ActualOldNativeBandTransportCompletePrice432
import ActualOldNativePathEnvelope432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 200000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
def actualOldNativeBandErrorCommonEnvelope432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K ηprice Kprice:ℝ)(hη:0<ηprice)(hK:0<Kprice)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativePathEnvelope432 (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a) where
  value i j p _ _:=
    (if endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1 then
      actualOldNativeBandErrorEnvelope432 F ηprice Kprice stride a i.2 j.2 p else 0) /
      (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a).weight i j p
  nonneg i j p _ _:=by
    apply div_nonneg
    · split
      · exact actualOldNativeBandErrorEnvelopeNonneg432 F ηprice Kprice stride a i.2 j.2 p hη hK
      · exact le_rfl
    · exact (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a).weight_nonneg i j p
theorem actualOldNativeBandErrorCommonEnvelopeWeighted432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K ηprice Kprice:ℝ)(hη:0<ηprice)(hK:0<Kprice)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(i j:Spin)(p:ActualOldNativeTwoBandPaths432×Fin 4)(c d:Fin 3):
    let A:=actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a
    let P:=actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a
    A.weight i j p*P.value i j p c d=
      if endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1 then
        actualOldNativeBandErrorEnvelope432 F ηprice Kprice stride a i.2 j.2 p else 0:=by
  dsimp only
  have hw:0<(actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a).weight i j p:=by
    dsimp [actualOldNativeBandError432];positivity
  unfold actualOldNativeBandErrorCommonEnvelope432
  field_simp
def actualOldNativeBandTransportCommonEnvelope432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(Kprice:ℝ)(hK:0≤Kprice)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativePathEnvelope432 (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a) where
  value i j p _ _:=
    (if endSigned i.1 (actualOldNativeBandRoute432 p)=j.1 then
      Kprice*actualOldNativeBandFourierMoment432 F stride a i.2 j.2 p/24 else 0) /
      (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a).weight i j p
  nonneg i j p _ _:=by
    apply div_nonneg
    · split
      · exact div_nonneg (mul_nonneg hK (actualOldNativeBandMomentNonneg432 F stride a p i.2 j.2)) (by norm_num)
      · exact le_rfl
    · exact (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a).weight_nonneg i j p
theorem actualOldNativeBandTransportCommonEnvelopeWeighted432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(Kprice:ℝ)(hK:0≤Kprice)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i j:Spin)(p:ActualOldNativeBandPath432)(c d:Fin 3):
    let A:=actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a
    let P:=actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride a
    A.weight i j p*P.value i j p c d=
      if endSigned i.1 (actualOldNativeBandRoute432 p)=j.1 then
        Kprice*actualOldNativeBandFourierMoment432 F stride a i.2 j.2 p/24 else 0:=by
  dsimp only
  have hw:0<(actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a).weight i j p:=by
    dsimp [actualOldNativeBandTransport432];positivity
  unfold actualOldNativeBandTransportCommonEnvelope432
  field_simp
theorem actualOldNativeBandErrorCommonEnvelopeEntry432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K ηprice Kprice:ℝ)(hη:0<ηprice)(hK:0<Kprice)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(i j:Spin)(p:ActualOldNativeTwoBandPaths432×Fin 4)(c d:Fin 3):
    let P:=actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a
    P.bank.weight i j p*‖P.bank.coeff i j p c d‖=
      if endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1 then
        actualOldNativeBandErrorEnvelope432 F ηprice Kprice stride a i.2 j.2 p else 0:=by
  let P:=actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a
  change _*‖(P.value i j p c d:ℂ)‖=_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nonneg i j p c d)]
  exact actualOldNativeBandErrorCommonEnvelopeWeighted432 F cut η K ηprice Kprice hη hK rm stride a i j p c d
theorem actualOldNativeBandTransportCommonEnvelopeEntry432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(Kprice:ℝ)(hK:0≤Kprice)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i j:Spin)(p:ActualOldNativeBandPath432)(c d:Fin 3):
    let P:=actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride a
    P.bank.weight i j p*‖P.bank.coeff i j p c d‖=
      if endSigned i.1 (actualOldNativeBandRoute432 p)=j.1 then
        Kprice*actualOldNativeBandFourierMoment432 F stride a i.2 j.2 p/24 else 0:=by
  let P:=actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride a
  change _*‖(P.value i j p c d:ℂ)‖=_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nonneg i j p c d)]
  exact actualOldNativeBandTransportCommonEnvelopeWeighted432 F cut Kprice hK rm stride a i j p c d

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorCommonEnvelopeWeighted432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportCommonEnvelopeWeighted432
