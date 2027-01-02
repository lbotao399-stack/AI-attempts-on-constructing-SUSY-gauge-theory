import ActualOldNativeBandErrorLineDerivativeEntry432
import ActualOldNativeDirectBandCoeffSmooth432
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
local notation "Pth" => ActualOldNativeTwoBandPaths432×Fin 4
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
def actualOldNativeBandErrorFrechetPriceBank432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (v:E)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(second:Bool):
    ActualCountableColorPath Spin Spin Read where
  Path _ _:=Pth
  coeff i j p c d:=
    let f:=fun v:E=>(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).coeff i j p c d
    ((if second then ‖fderiv ℝ (fderiv ℝ f) v‖ else ‖fderiv ℝ f v‖):ℝ)
  lift i j p:=(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).lift i j p
  reads i j p:=(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).reads i j p
  weight i j p:=(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).weight i j p
  weight_nonneg i j p:=(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).weight_nonneg i j p
theorem actualOldNativeBandErrorFrechetEntryPrice432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v:E)(hv:‖v‖≤R)(cut:NativeSite n)(η K:ℝ)(hη:0<η)(hK:0<K)
    (hvCap:‖v‖<K*η/36)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (second:Bool)(i j:Spin)(p:Pth)(c d:Fin 3):
    let D:=actualOldNativeBandErrorFrechetPriceBank432 F v cut η K rm stride a second
    D.weight i j p*‖D.coeff i j p c d‖≤
      if endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1 then
        actualOldNativeBandErrorEnvelope432 F 1 (8*(B+C+B^2)) stride a i.2 j.2 p else 0:=by
  let f:=fun v:E=>(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).coeff i j p c d
  let w:ℝ:=(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).weight i j p
  let M:ℝ:=if endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1 then
      actualOldNativeBandErrorEnvelope432 F 1 (4*(B+C+B^2)) stride a i.2 j.2 p else 0
  have hw:0<w:=by dsimp [w,actualOldNativeBandError432];positivity
  have hM:0≤M:=by
    dsimp [M]
    split
    · exact actualOldNativeBandErrorEnvelopeNonneg432 F 1 (4*(B+C+B^2)) stride a i.2 j.2 p (by norm_num) (by positivity)
    · exact le_rfl
  have hF:ContDiffAt ℝ 2 f v:=(actualOldNativeDirectBandErrorCoeffSmooth432 F cut η K rm stride a i j p c d).contDiffAt
  have h1(u:E)(hu:‖u‖≤1):‖deriv (fun t:ℝ=>f (v+t • u)) 0‖≤M/w:=by
    have h:=actualOldNativeBandErrorLineDerivativeEntry432 F R B C hB hC hFrame v u hv hu cut η K hη hK hvCap rm stride a 1 (Or.inl rfl) i j p c d
    apply (le_div_iff₀ hw).mpr
    rw [mul_comm]
    exact (by simpa only [actualOldNativeBandErrorLineDerivative432,iteratedDeriv_one,f,w,M] using h)
  have h2(u:E)(hu:‖u‖≤1):‖iteratedDeriv 2 (fun t:ℝ=>f (v+t • u)) 0‖≤M/w:=by
    have h:=actualOldNativeBandErrorLineDerivativeEntry432 F R B C hB hC hFrame v u hv hu cut η K hη hK hvCap rm stride a 2 (Or.inr rfl) i j p c d
    apply (le_div_iff₀ hw).mpr
    rw [mul_comm]
    exact (by simpa only [actualOldNativeBandErrorLineDerivative432,f,w,M] using h)
  have h:=actualNativeLocalLineToFDerivPrice432 f v hF (M/w) (M/w) (div_nonneg hM hw.le) (div_nonneg hM hw.le) h1 h2
  have hDouble:2*M=(if endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1 then
      actualOldNativeBandErrorEnvelope432 F 1 (8*(B+C+B^2)) stride a i.2 j.2 p else 0):=by
    dsimp [M];split <;> (try simp only [actualOldNativeBandErrorEnvelope432]) <;> ring
  rw [←hDouble]
  change w*‖(((if second then ‖fderiv ℝ (fderiv ℝ f) v‖ else ‖fderiv ℝ f v‖):ℝ):ℂ)‖≤2*M
  rw [Complex.norm_real]
  cases second
  · simp only [Bool.false_eq_true,if_false,Real.norm_eq_abs]
    rw [abs_of_nonneg (norm_nonneg (fderiv ℝ f v))]
    calc
      _≤w*(M/w):=mul_le_mul_of_nonneg_left h.1 hw.le
      _=M:=by field_simp
      _≤_:=by linarith
  · simp only [if_true,Real.norm_eq_abs]
    rw [abs_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ f) v))]
    calc
      _≤w*(2*(M/w)):=mul_le_mul_of_nonneg_left h.2 hw.le
      _=2*M:=by field_simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorFrechetEntryPrice432
