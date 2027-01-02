import ActualNativeFlatScalarWordJetEnvelope432
import ActualOldNativeDirectSmoothCorrectorCommonJet432
import ActualNativeCommonFieldJetClosure432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
def actualOldNativeDirectSmoothPathField432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualNativePathField432 (actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a) E:=
  fun i j p v=>(actualOldNativeSmoothColorColumn432 L hL hn (Uexp v) cut rm a).coeff i j p
def actualOldNativeDirectCorrectorPathField432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)(ζ:ℂ)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualNativePathField432 (actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm a) E:=
  fun i j p v=>(actualOldNativeCompressionCorrector432 W L hW hL hn ζ (Uexp v) cut rm a).coeff i j p
theorem actualOldNativeDirectSmoothCommonFieldJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
    let f:=actualOldNativeDirectSmoothPathField432 L hL hn cut rm a
    let P:=actualNativeFlatScalarWordJetEnvelope432 A (4*(B+C+B^2)) (by positivity)
      (fun i j p=>(actualOldNativeSmoothPathRoute432 L p).length)
    ActualNativeCommonFieldJetBound432 A f P (Metric.closedBall (0:E) R):=by
  let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
  let f:=actualOldNativeDirectSmoothPathField432 L hL hn cut rm a
  let P:=actualNativeFlatScalarWordJetEnvelope432 A (4*(B+C+B^2)) (by positivity) (fun i j p=>(actualOldNativeSmoothPathRoute432 L p).length)
  constructor
  · intro i j p c d
    exact actualOldNativeDirectSmoothColumnCoeffSmooth432 L hL hn cut rm a i j p c d
  · intro i j p c d x hx
    have hn':‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have h:=(actualOldNativeDirectSmoothCommonValueJet432 R B C hB hC hFrame x 0 hn' (by simp) L hL hn cut rm a i j p c d).1
    change ‖(actualOldNativeSmoothColorColumn432 L hL hn (Uexp (x+(0:ℝ) • (0:E))) cut rm a).coeff i j p c d‖≤P.e0 i j p c d at h
    rw [zero_smul,add_zero] at h
    exact h
  · intro i j p c d x hx u hu
    have hn':‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    exact (actualOldNativeDirectSmoothCommonValueJet432 R B C hB hC hFrame x u hn' hu L hL hn cut rm a i j p c d).2.1
  · intro i j p c d x hx u hu
    have hn':‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    exact (actualOldNativeDirectSmoothCommonValueJet432 R B C hB hC hFrame x u hn' hu L hL hn cut rm a i j p c d).2.2
theorem actualOldNativeDirectCorrectorCommonFieldJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)(ζ:ℂ)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    let A:=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm a
    let f:=actualOldNativeDirectCorrectorPathField432 W L hW hL hn ζ cut rm a
    let P:=actualNativeFlatScalarWordJetEnvelope432 A (4*(B+C+B^2)) (by positivity)
      (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    ActualNativeCommonFieldJetBound432 A f P (Metric.closedBall (0:E) R):=by
  let A:=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm a
  let f:=actualOldNativeDirectCorrectorPathField432 W L hW hL hn ζ cut rm a
  let P:=actualNativeFlatScalarWordJetEnvelope432 A (4*(B+C+B^2)) (by positivity) (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
  constructor
  · intro i j p c d
    exact actualOldNativeDirectCorrectorCoeffSmooth432 W L hW hL hn ζ cut rm a i j p c d
  · intro i j p c d x hx
    have hn':‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have h:=(actualOldNativeDirectCorrectorCommonValueJet432 R B C hB hC hFrame x 0 hn' (by simp) W L hW hL hn ζ cut rm a i j p c d).1
    change ‖(actualOldNativeCompressionCorrector432 W L hW hL hn ζ (Uexp (x+(0:ℝ) • (0:E))) cut rm a).coeff i j p c d‖≤P.e0 i j p c d at h
    rw [zero_smul,add_zero] at h
    exact h
  · intro i j p c d x hx u hu
    have hn':‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    exact (actualOldNativeDirectCorrectorCommonValueJet432 R B C hB hC hFrame x u hn' hu W L hW hL hn ζ cut rm a i j p c d).2.1
  · intro i j p c d x hx u hu
    have hn':‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    exact (actualOldNativeDirectCorrectorCommonValueJet432 R B C hB hC hFrame x u hn' hu W L hW hL hn ζ cut rm a i j p c d).2.2
theorem actualOldNativeCorrectorFlatJetWeightReserve432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
 (ζ:ℂ)(cut:NativeSite n)(rm:Link n→List Read)(a s K:ℝ)(hs:0<s)(hK:0≤K)
 (i j:ActualOldNativeSpinCompression432 n m)(p:LiftVector):
 let A:=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm a
 let A':=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm (a+s)
 let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
 A.weight i j p*P.e1 i j p 0 0≤(K*(2*Real.exp s/s^2))*(A'.weight i j p*‖A'.coeff i j p 0 0‖):=by
  let A:=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm a
  let A':=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm (a+s)
  let l:ℝ:=(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length
  let M:ℝ:=‖A.coeff i j p 0 0‖
  have hM:0≤M:=norm_nonneg _
  have hsame:A'.coeff i j p 0 0=A.coeff i j p 0 0:=rfl
  dsimp only
  rw [hsame]
  change Real.exp (a*l)*(M*(K*(1+l)^2))≤(K*(2*Real.exp s/s^2))*(Real.exp ((a+s)*l)*M)
  have h:=actualOldNativeLengthSquareContourReserve432 s a l hs (by positivity)
  calc
    _=(M*K)*((1+l)^2*Real.exp (a*l)):=by ring
    _≤(M*K)*((2*Real.exp s/s^2)*Real.exp ((a+s)*l)):=mul_le_mul_of_nonneg_left h (mul_nonneg hM hK)
    _=_:=by ring
theorem actualOldNativeSmoothFlatJetWeightBound432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (cut:NativeSite n)(rm:Link n→List Read)(a K:ℝ)(hK:0≤K)
 (i:ActualOldNativeSpinSite432 n)(j:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 L):
 let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
 let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun i j p=>(actualOldNativeSmoothPathRoute432 L p).length)
 A.weight i j p*P.e1 i j p 0 0≤(K*(1+16*(L:ℝ))^2)*(A.weight i j p*‖A.coeff i j p 0 0‖):=by
  let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
  let l:ℝ:=(actualOldNativeSmoothPathRoute432 L p).length
  have hl:l≤16*(L:ℝ):=by dsimp [l];exact_mod_cast actualOldNativeSmoothRouteLength432 L p
  have h0:0≤1+l:=by dsimp [l];positivity
  have hsq:(1+l)^2≤(1+16*(L:ℝ))^2:=pow_le_pow_left₀ h0 (by linarith) _
  let M:=A.weight i j p*‖A.coeff i j p 0 0‖
  have hM:0≤M:=mul_nonneg (A.weight_nonneg i j p) (norm_nonneg _)
  change A.weight i j p*(‖A.coeff i j p 0 0‖*(K*(1+l)^2))≤_
  calc
    _=(M*K)*(1+l)^2:=by dsimp [M];ring
    _≤(M*K)*(1+16*(L:ℝ))^2:=mul_le_mul_of_nonneg_left hsq (mul_nonneg hM hK)
    _=_:=by dsimp [M];ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectSmoothCommonFieldJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectCorrectorCommonFieldJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectorFlatJetWeightReserve432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothFlatJetWeightBound432
