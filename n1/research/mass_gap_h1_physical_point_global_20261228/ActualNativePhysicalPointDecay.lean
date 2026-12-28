import XuGap.ActualGlobalPointBlocksLocalSource
import XuGap.ActualSequentialUltrafilterSmall
noncomputable section
open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ)≤atTop)
variable (e:ℕ→ℝ) (he:∀ n,0<e n) (he1:∀ n,e n≤1) (he0:Tendsto e atTop (𝓝 0))
variable (i:ι) (w:WardLocality X.fields)
variable (a:ℝ) (ha:0≤a) (p:ℕ) (hp:a≤p)
variable {C K:ℝ} (hC:0≤C) (hK:0≤K)
variable (hF:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form i) E 0‖≤C*E^a)
variable (hG:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0‖≤K*E^a)
variable (hStrict:Tendsto (fun E:ℝ=>‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0 X.fields.vacuum‖/E^a)
      (𝓝[>] 0) (𝓝 0))
variable (G:Superalgebra (actualJointSpectrum U S e (fun n=>(he n).le) he).resolution.smooth)
variable (grade:Grading (actualJointSpectrum U S e (fun n=>(he n).le) he).resolution.smooth)
variable (ward:WardCore G grade)
variable (pCut:EnergyCut (G.P 0) (actualJointSpectrum U S e (fun n=>(he n).le) he).cut)
variable (f₀:ShortSeed (1/16)) (b:ℝ) (hb:0≤b)

include hU he1 he0 w ha hp hC hK hF hG hStrict ward hb in
theorem actualNativePhysicalPoint_decayAlong
    (hLocal:ActualPhysicalLocalMeasurement X U e he i a G grade pCut f₀ b) :
    Tendsto (fun n=>‖(↑((e n)^(-a)):ℂ) • physicalPoint (X.fields.form i) (e n) 0‖)
      (U:Filter ℕ) (𝓝 0) := by
  obtain ⟨B,wF⟩:=actualFieldGrowth_fromSmall (X.fields.form i) a ha hC hF
  let d:=p+fieldDegree (X.fields.form i)
  let c:=B*3^d
  have hc:0≤c:=mul_nonneg wF.constant (by positivity)
  have hGrowth:=actualPointGrowth_scaledPadded (X.fields.form i) e he he1 hp wF
  let A:ℕ→ℂ:=fun n=>↑((e n)^(-a))
  let Blocks:=fun f=>actualGlobalPointBlocks X e he A i f d hc hGrowth
  let D:=actualGlobalOriginArray X e A i
  have hRead : NativeSchwartz.Tested S e Blocks D := by
    intro f l m n
    exact actualGlobalPointBlocks_tested X e he A i f d hc hGrowth l m n
  have hLoc:=actualGlobalPointBlocks_localSource X U hU e he he1 he0 i w a ha p d hp hC hK hF hG hStrict G grade pCut f₀ b hLocal hc hGrowth
  have hMass : (∫ x,(actualPositiveWeight x).re)=1 := by
    change (∫ x,Complex.reCLM (actualPositiveWeight x))=1
    rw [Complex.reCLM.integral_comp_comm actualPositiveWeight.integrable,actualPositiveWeight_mass]
    simp
  have h:=NativeSchwartz.original_decay S e (fun n=>(he n).le) Blocks D he U G grade ward pCut hb f₀
    (fun x=>(actualPositiveWeight x).re) actualPositiveWeight_nonneg
    (Complex.continuous_re.comp actualPositiveWeight.continuous)
    (Complex.reCLM.integrable_comp actualPositiveWeight.integrable)
    actualPositiveWeight_zero hMass hRead hLoc
  refine h.congr' (Eventually.of_forall fun n=>?_ )
  congr 1
  unfold D actualGlobalOriginArray A
  simp only [Nat.cast_one,mul_one,mul_smul_comm,smul_mul_assoc]
  rw [physicalPoint_nested (X.fields.form i) (show e n≤e n*(2+(1:ℝ)+1) from by nlinarith [he n])]

#print axioms XuGap.ActualUltraPreHilbert.actualNativePhysicalPoint_decayAlong
end ActualUltraPreHilbert
end XuGap
