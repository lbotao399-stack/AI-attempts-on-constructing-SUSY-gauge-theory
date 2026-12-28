import XuGap.ActualPhysicalLocalMeasurementFromShell
import XuGap.ActualNativePhysicalPointDecay

noncomputable section
open Filter Topology MeasureTheory
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X : ContinuumSector S L ι)
  (U : Ultrafilter ℕ) (hU:(U:Filter ℕ)≤atTop)
  (e:ℕ→ℝ) (he:∀ n,0<e n) (he1:∀ n,e n≤1) (he0:Tendsto e atTop (𝓝 0))
  (i:ι) (w:WardLocality X.fields) (a:ℝ) (ha:0≤a) (p:ℕ) (hp:a≤p)
variable {C K:ℝ} (hC:0≤C) (hK:0≤K)
  (hF:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form i) E 0‖≤C*E^a)
  (hG:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0‖≤K*E^a)

include he he1 ha hp hC hK hF hG in
set_option maxHeartbeats 1500000 in
theorem actualPhysicalPoint_pairPaddedGrowth :
    ∃ d:ℕ,∃ M:ℝ,0≤M ∧
      ∀ j:ι,j=i ∨ j=X.fields.conjugate i → ∀ n k l:ℕ,
        ‖(↑((e n)^(-a)):ℂ) • physicalPoint (X.fields.form j) (e n*(2+(k:ℝ)+l)) 0‖≤
          M*(1+(k:ℝ)+l)^d := by
  obtain ⟨B,wF⟩:=actualFieldGrowth_fromSmall (X.fields.form i) a ha hC hF
  obtain ⟨D,wG⟩:=actualFieldGrowth_fromSmall (X.fields.form (X.fields.conjugate i)) a ha hK hG
  let dF:=p+fieldDegree (X.fields.form i)
  let dG:=p+fieldDegree (X.fields.form (X.fields.conjugate i))
  let mF:=B*3^dF
  let mG:=D*3^dG
  have hMF:0≤mF:=mul_nonneg wF.constant (by positivity)
  have hMG:0≤mG:=mul_nonneg wG.constant (by positivity)
  refine ⟨max dF dG,mF+mG,add_nonneg hMF hMG,fun j hj n k l=>?_⟩
  rcases hj with hj|hj
  · rw [hj]
    refine (actualPointGrowth_scaledPadded (X.fields.form i) e he he1 hp wF n k l).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right hMG) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) l] : 1≤1+(k:ℝ)+l) (le_max_left dF dG))
      (by positivity) (add_nonneg hMF hMG)
  · rw [hj]
    refine (actualPointGrowth_scaledPadded (X.fields.form (X.fields.conjugate i)) e he he1 hp wG n k l).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left hMF) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) l] : 1≤1+(k:ℝ)+l) (le_max_right dF dG))
      (by positivity) (add_nonneg hMF hMG)

variable
  (hStrict:Tendsto (fun E:ℝ=>‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0 X.fields.vacuum‖/E^a)
      (𝓝[>] 0) (𝓝 0))
  (f₀:ShortSeed (1/16))

include hU he he1 he0 w ha hp hC hK hF hG hStrict f₀ in
theorem actualNativePhysicalPoint_decayFromShell
    (hStrong : ∀ (f:SpaceTest) (η:ℝ),0<η→η≤1→NativeSchwartz.LocalTest η f →
      ∀ r:ℕ,
      ActualRawLinearShell S U e (actualOriginalTimeReadFamily X e i f (fun n=>↑((e n)^(-a))) r) ∧
      ActualRawLinearShell S U e (actualOriginalTimeReadFamily X e (X.fields.conjugate i)
        (actualConjugateSpaceTest f) (fun n=>↑((e n)^(-a))) r)) :
    Tendsto (fun n=>‖(↑((e n)^(-a)):ℂ) • physicalPoint (X.fields.form i) (e n) 0‖)
      (U:Filter ℕ) (𝓝 0) := by
  let T:=actualJointSpectrum U S e (fun n=>(he n).le) he
  let G:=actualNativeSuperalgebra X e he U
  let grade:=actualNativeGrading X e he U
  let pCut:EnergyCut (G.P 0) T.cut:=(actualNativeSuperalgebra_generators X e he U 0).cutoff
  have hW:WardCore G grade:=actualNativeWardCore X e he U
  have hb:0≤actualSlopeCost f₀.f:=integral_nonneg (fun _=>norm_nonneg _)
  have hGrowth:=actualPhysicalPoint_pairPaddedGrowth X e he he1 i a ha p hp hC hK hF hG
  have hLocal:=actualPhysicalLocalMeasurement_fromShell X U e he i a w f₀ hGrowth hStrong
  exact actualNativePhysicalPoint_decayAlong X U hU e he he1 he0 i w a ha p hp hC hK hF hG hStrict
    G grade hW pCut f₀ (actualSlopeCost f₀.f) hb hLocal

#print axioms XuGap.ActualUltraPreHilbert.actualPhysicalPoint_pairPaddedGrowth
#print axioms XuGap.ActualUltraPreHilbert.actualNativePhysicalPoint_decayFromShell
end ActualUltraPreHilbert
end XuGap
