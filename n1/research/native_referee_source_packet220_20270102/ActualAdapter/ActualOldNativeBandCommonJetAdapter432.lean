import ActualOldNativeCoarseBandCommonEnvelopes432
import ActualOldNativeBandErrorCommonValueJet432
import ActualOldNativeBandTransportCommonValueJet432
import ActualNativePathCommonJetEnvelope432
import ActualNativeLineHessianOperatorPrice432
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
def actualOldNativeBandErrorCommonJetEnvelope432(F:LiftVector→Fin 4→Fin 4→ℂ)(B C:ℝ)(hB:0<B)(hC:0<C)
    (cut:NativeSite n)(η K:ℝ)(hη:0<η)(hK:0<K)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualNativeCommonPathJetEnvelope432 (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a) where
  e0 := (actualOldNativeBandErrorCommonEnvelope432 F cut η K η K hη hK rm stride a).value
  e1 := (actualOldNativeBandErrorCommonEnvelope432 F cut η K 1 (8*(B+C+B^2)) (by norm_num) (by positivity) rm stride a).value
  e2 := (actualOldNativeBandErrorCommonEnvelope432 F cut η K 1 (8*(B+C+B^2)) (by norm_num) (by positivity) rm stride a).value
  pos0 := (actualOldNativeBandErrorCommonEnvelope432 F cut η K η K hη hK rm stride a).nonneg
  pos1 := (actualOldNativeBandErrorCommonEnvelope432 F cut η K 1 (8*(B+C+B^2)) (by norm_num) (by positivity) rm stride a).nonneg
  pos2 := (actualOldNativeBandErrorCommonEnvelope432 F cut η K 1 (8*(B+C+B^2)) (by norm_num) (by positivity) rm stride a).nonneg
def actualOldNativeBandTransportCommonJetEnvelope432(F:LiftVector→Fin 4→Fin 4→ℂ)(B C:ℝ)(hB:0<B)(hC:0<C)
    (cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualNativeCommonPathJetEnvelope432 (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a) where
  e0 := (actualOldNativeBandTransportCommonEnvelope432 F cut 1 (by norm_num) rm stride a).value
  e1 := (actualOldNativeBandTransportCommonEnvelope432 F cut (8*(B+C+B^2)) (by positivity) rm stride a).value
  e2 := (actualOldNativeBandTransportCommonEnvelope432 F cut (8*(B+C+B^2)) (by positivity) rm stride a).value
  pos0 := (actualOldNativeBandTransportCommonEnvelope432 F cut 1 (by norm_num) rm stride a).nonneg
  pos1 := (actualOldNativeBandTransportCommonEnvelope432 F cut (8*(B+C+B^2)) (by positivity) rm stride a).nonneg
  pos2 := (actualOldNativeBandTransportCommonEnvelope432 F cut (8*(B+C+B^2)) (by positivity) rm stride a).nonneg
def actualOldNativeBandErrorPathLine432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(v u:E):
    ActualNativePathLine432 (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a):=
  fun i j p t=>(actualOldNativeBandError432 F (Uexp (v+t • u)) cut η K rm stride a).coeff i j p
def actualOldNativeBandTransportPathLine432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(v u:E):
    ActualNativePathLine432 (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a):=
  fun i j p t=>(actualOldNativeBandTransport432 F (Uexp (v+t • u)) cut rm stride a).coeff i j p
theorem actualOldNativeBandErrorPathLineC2_432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(v u:E):
    actualNativePathLineC2_432 (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
      (actualOldNativeBandErrorPathLine432 F cut η K rm stride a v u):=by
  intro i j p c d
  have hline:ContDiff ℝ 2 (fun t:ℝ=>v+t • u):=by fun_prop
  exact (actualOldNativeDirectBandErrorCoeffSmooth432 F cut η K rm stride a i j p c d).comp hline
theorem actualOldNativeBandTransportPathLineC2_432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(v u:E):
    actualNativePathLineC2_432 (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a)
      (actualOldNativeBandTransportPathLine432 F cut rm stride a v u):=by
  intro i j p c d
  have hline:ContDiff ℝ 2 (fun t:ℝ=>v+t • u):=by fun_prop
  exact (actualOldNativeDirectBandTransportCoeffSmooth432 F cut rm stride a i j p c d).comp hline
theorem actualOldNativeBandErrorPathLineValueJet432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (cut:NativeSite n)(η K:ℝ)(hη:0<η)(hK:0<K)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(hcap:‖v‖<K*η/36)
    (i j:Spin)(p:ActualOldNativeTwoBandPaths432×Fin 4)(c d:Fin 3):
    let A:=actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a
    let J:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a
    let l:=actualOldNativeBandErrorPathLine432 F cut η K rm stride a v u
    ‖l i j p 0 c d‖≤J.e0 i j p c d ∧
    ‖(actualNativePathLineD1_432 A l 0).coeff i j p c d‖≤J.e1 i j p c d ∧
    ‖(actualNativePathLineD2_432 A l 0).coeff i j p c d‖≤J.e2 i j p c d:=by
  let f:=fun v:E=>(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).coeff i j p c d
  let P:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a
  have h:=actualOldNativeBandErrorCommonValueJet432 F R B C hB hC hFrame cut η K hη hK rm stride a i j p c d
  obtain ⟨hF,hcapAll⟩:=h
  obtain ⟨h0,h1,h2⟩:=hcapAll v hv hcap
  change ‖fderiv ℝ f v‖≤P.e1 i j p c d at h1
  change ‖fderiv ℝ (fderiv ℝ f) v‖≤P.e2 i j p c d at h2
  have hL:=actualNativeLocalRealLineFDeriv432 f v u hF.contDiffAt
  change ‖f (v+(0:ℝ) • u)‖≤P.e0 i j p c d ∧ ‖deriv (fun t:ℝ=>f (v+t • u)) 0‖≤P.e1 i j p c d ∧
    ‖iteratedDeriv 2 (fun t:ℝ=>f (v+t • u)) 0‖≤P.e2 i j p c d
  rw [zero_smul,add_zero,hL.1,hL.2]
  refine ⟨h0,?_,?_⟩
  · exact ((fderiv ℝ f v).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (P.pos1 i j p c d)))
  · calc
      _≤‖fderiv ℝ (fderiv ℝ f) v u‖*‖u‖:=(fderiv ℝ (fderiv ℝ f) v u).le_opNorm u
      _≤(‖fderiv ℝ (fderiv ℝ f) v‖*‖u‖)*‖u‖:=mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) v).le_opNorm u) (norm_nonneg _)
      _≤_:=by
        have hp:‖fderiv ℝ (fderiv ℝ f) v‖*‖u‖≤P.e2 i j p c d:=
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (P.pos2 i j p c d))
        exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (P.pos2 i j p c d))

theorem actualOldNativeBandTransportPathLineValueJet432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)
    (i j:Spin)(p:ActualOldNativeBandPath432)(c d:Fin 3):
    let A:=actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a
    let J:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a
    let l:=actualOldNativeBandTransportPathLine432 F cut rm stride a v u
    ‖l i j p 0 c d‖≤J.e0 i j p c d ∧
    ‖(actualNativePathLineD1_432 A l 0).coeff i j p c d‖≤J.e1 i j p c d ∧
    ‖(actualNativePathLineD2_432 A l 0).coeff i j p c d‖≤J.e2 i j p c d:=by
  let f:=fun v:E=>(actualOldNativeBandTransport432 F (Uexp v) cut rm stride a).coeff i j p c d
  let P:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a
  have h:=actualOldNativeBandTransportCommonValueJet432 F R B C hB hC hFrame cut rm stride a ha i j p c d
  obtain ⟨hF,hcapAll⟩:=h
  obtain ⟨h0,h1,h2⟩:=hcapAll v hv
  change ‖fderiv ℝ f v‖≤P.e1 i j p c d at h1
  change ‖fderiv ℝ (fderiv ℝ f) v‖≤P.e2 i j p c d at h2
  have hL:=actualNativeLocalRealLineFDeriv432 f v u hF.contDiffAt
  change ‖f (v+(0:ℝ) • u)‖≤P.e0 i j p c d ∧ ‖deriv (fun t:ℝ=>f (v+t • u)) 0‖≤P.e1 i j p c d ∧
    ‖iteratedDeriv 2 (fun t:ℝ=>f (v+t • u)) 0‖≤P.e2 i j p c d
  rw [zero_smul,add_zero,hL.1,hL.2]
  refine ⟨h0,?_,?_⟩
  · exact ((fderiv ℝ f v).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (P.pos1 i j p c d)))
  · calc
      _≤‖fderiv ℝ (fderiv ℝ f) v u‖*‖u‖:=(fderiv ℝ (fderiv ℝ f) v u).le_opNorm u
      _≤(‖fderiv ℝ (fderiv ℝ f) v‖*‖u‖)*‖u‖:=mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) v).le_opNorm u) (norm_nonneg _)
      _≤_:=by
        have hp:‖fderiv ℝ (fderiv ℝ f) v‖*‖u‖≤P.e2 i j p c d:=
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (P.pos2 i j p c d))
        exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (P.pos2 i j p c d))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorPathLineC2_432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportPathLineC2_432

#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorPathLineValueJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportPathLineValueJet432
