import Step05ActualNativeFineP3P4RootTensor432
import Step05ActualNativeEllPolarizedPinned432
import Step05ActualNativeRootPinAlgebra432

/-! All actual F/E row coefficients through degree 3 carry one
common genuine rooted and pinned bound in the true fine metric,
before the physical period. Same original admitted ell bank and
literal direct face, no independent fitted row. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance fineRowN:NeZero N.val:=⟨N.ne_zero⟩
local instance fineRowMetric:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "R"=>Site N.val
local notation "r0"=>nativeCenteredParent (m:=N.val) 1
local notation "i0"=>rawTopNativeFineTensorAnchor432 (n:=N.val) (m:=N.val) 1

def rawTopNativeFineRowRootPinConst432(J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  let η:=actualOldHistUniformContourWidth432 J κmin row/4
  1+∑j:Fin 4,∑c:Fin 3,|rawTopNativeJetTensorCap432 j.val c*
    rawTopNativeJetPolyCap432 j.val η*Real.exp (2*η)| *
      (1+|(Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row|)

theorem rawTopNativeFineRowRootPinConstOne432(J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):
    1≤rawTopNativeFineRowRootPinConst432 J κmin row:=by
  unfold rawTopNativeFineRowRootPinConst432
  dsimp
  apply le_add_of_nonneg_right
  positivity

theorem rawTopNativeFineAllRowsRootPin432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (k:ℕ)(hk:k≤3)(a:HistTwo)(c:Fin 3):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let C:=rawTopNativeFineRowRootPinConst432 J κmin row
    let ρ:=η/16
    rawTopNativeRootPinBound432 r0 i0 ρ (rawTopNativeFineFRowTensor432 k a c) C∧
    rawTopNativeRootPinBound432 r0 i0 ρ (rawTopNativeFineERowTensor432 k steps row a c) C:=by
  intro η C ρ
  let A:=rawTopNativeJetTensorCap432 k c*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)
  let M:= (Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row
  let σ:=rawTopNativeJetAbsorbRate432 η k
  have hη:0<η:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow a a).1
  have hρ:ρ≤σ:=by
    unfold ρ σ rawTopNativeJetAbsorbRate432
    apply div_le_div_of_nonneg_left hη.le (by positivity)
    have hkr:(k:ℝ)≤3:=by exact_mod_cast hk
    linarith
  have hP0:0≤rawTopNativeJetPolyCap432 k η:=by
    unfold rawTopNativeJetPolyCap432
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (by norm_num) hη.le) _)
  have hColor:0≤rawTopNativePhysicalJetColorCap432:=Finset.sum_nonneg (fun c _=>norm_nonneg (colorBasis c))
  have hT0:0≤rawTopNativeJetTensorCap432 k c:=by
    unfold rawTopNativeJetTensorCap432
    positivity
  have hA0:0≤A:=mul_nonneg (mul_nonneg hT0 hP0) (Real.exp_nonneg _)
  have hF:=rawTopNativeFinePolarRootPinMass432 (n:=N.val) (k:=k) (m:=N.val) 1 (by simp) η hη a c
  have hFp:rawTopNativeRootPinBound432 r0 i0 σ (rawTopNativeFineFRowTensor432 k a c) A:=by
    refine ⟨hA0,?_ ,?_⟩
    · intro x;simpa only [σ,A,M,η,rawTopNativeFineTensorAnchor432,mul_assoc,mul_left_comm,rawTopNativeTensorRootWeight432,rawTopNativeFineFRowTensor432,rawTopNativeEllPolarizedWeight432,mul_comm] using hF.1 x
    · intro s q0;simpa only [σ,A,M,η,rawTopNativeFineTensorAnchor432,mul_assoc,mul_left_comm,rawTopNativePinnedTensorMass432,rawTopNativeTensorRootWeight432,rawTopNativeFineFRowTensor432,
        rawTopNativeEllPolarizedWeight432,mul_comm] using hF.2 s q0
  have hEroot(x:R):∑q:Fin k→S,rawTopNativeTensorRootWeight432 r0 i0 σ
      (rawTopNativeFineERowTensor432 k steps row a c) x q≤A*M:=by
    simpa only [σ,A,M,η,rawTopNativeFineTensorAnchor432,mul_assoc,mul_left_comm,rawTopNativeFineERowTensor432,rawTopNativeTensorRootWeight432,rawTopNativeEllPolarizedWeight432,mul_comm,mul_assoc] using
      rawTopNativeEllPolarizedRootCap432 (n:=N.val) (m:=N.val) (k:=k) 1 (by simp:N.val=1*N.val) J steps hA hJ κmin hmin hκ row hRow a c x
  have hEpin(s:Fin k)(q0:S):rawTopNativePinnedTensorMass432 r0 i0 σ
      (rawTopNativeFineERowTensor432 k steps row a c) s q0≤A*M:=by
    simpa only [σ,A,M,η,rawTopNativeFineTensorAnchor432,mul_assoc,mul_left_comm,rawTopNativePinnedTensorMass432,rawTopNativeFineERowTensor432,rawTopNativeTensorRootWeight432,rawTopNativeEllPolarizedWeight432,mul_comm,mul_assoc] using
      rawTopNativeEllPolarizedPinnedCap432 (n:=N.val) (m:=N.val) (k:=k) 1 (by simp:N.val=1*N.val) J steps hA hJ κmin hmin hκ row hRow a c s q0
  have hAM:0≤A*M:=(Finset.sum_nonneg (fun q _=>by unfold rawTopNativeTensorRootWeight432;positivity)).trans (hEroot (Classical.choice inferInstance))
  have hEp:rawTopNativeRootPinBound432 r0 i0 σ (rawTopNativeFineERowTensor432 k steps row a c) (A*M):=⟨hAM,hEroot,hEpin⟩
  let j:Fin 4:=⟨k,by omega⟩
  let W:=fun j:Fin 4=>fun c:Fin 3=>|rawTopNativeJetTensorCap432 j.val c*
    rawTopNativeJetPolyCap432 j.val η*Real.exp (2*η)|
  have hW:|A|≤∑t:Fin 4,∑d:Fin 3,W t d:=by
    exact (Finset.single_le_sum (f:=W j) (fun _ _=>abs_nonneg _) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (f:=fun t=>∑d:Fin 3,W t d) (fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _) (Finset.mem_univ j))
  have hBound:|A| *(1+|M|)≤C:=by
    unfold C rawTopNativeFineRowRootPinConst432
    change _≤1+(∑t:Fin 4,∑d:Fin 3,W t d*(1+|M|))
    simp_rw [←Finset.sum_mul]
    have he:=mul_le_mul_of_nonneg_right hW (by positivity:0≤1+|M|)
    linarith
  have hAC:A≤C:=by rw [abs_of_nonneg hA0] at hBound;nlinarith [mul_nonneg hA0 (abs_nonneg M)]
  have hAMC:A*M≤C:=by
    calc
      _≤|A| *(1+|M|):=by rw [abs_of_nonneg hA0];gcongr;exact (le_abs_self M).trans (by linarith)
      _≤_:=hBound
  exact ⟨rawTopNativeRootPinBoundMono432 r0 i0 ρ _ A C (rawTopNativeRootPinWeak432 r0 i0 ρ σ hρ _ A hFp) hAC,
    rawTopNativeRootPinBoundMono432 r0 i0 ρ _ (A*M) C (rawTopNativeRootPinWeak432 r0 i0 ρ σ hρ _ (A*M) hEp) hAMC⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineAllRowsRootPin432
