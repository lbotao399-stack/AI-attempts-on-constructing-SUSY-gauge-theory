import XuGap.ActualGlobalPointBlocks
import XuGap.ActualOriginalLocalPairFromPhysicalPoint
import XuGap.ActualConjugateSpaceTest
import D4Bridge.PointZero
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ)≤atTop)
variable (e:ℕ→ℝ) (he:∀ n,0<e n) (he1:∀ n,e n≤1) (he0:Tendsto e atTop (𝓝 0))
variable (i:ι) (w:WardLocality X.fields)
variable (a:ℝ) (ha:0≤a) (p d:ℕ) (hp:a≤p)
variable {C K:ℝ} (hC:0≤C) (hK:0≤K)
variable (hF:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form i) E 0‖≤C*E^a)
variable (hG:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0‖≤K*E^a)
variable (hStrict:Tendsto (fun E:ℝ=>‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0 X.fields.vacuum‖/E^a)
      (𝓝[>] 0) (𝓝 0))
variable (T:JointSpectrum (Hilbert U S e (fun n=>(he n).le)))
variable (G:Superalgebra (actualJointSpectrum U S e (fun n=>(he n).le) he).resolution.smooth)
variable (grade:Grading (actualJointSpectrum U S e (fun n=>(he n).le) he).resolution.smooth)
variable (pCut:EnergyCut (G.P 0) (actualJointSpectrum U S e (fun n=>(he n).le) he).cut)
variable (f₀:ShortSeed (1/16)) (b:ℝ)

/-- Exact remaining local D5 interface, on the same original pair and same graph.
No extra global test row bound, field approximation or operator locality. -/
def ActualPhysicalLocalMeasurement : Prop :=
  ∀ (f:SpaceTest) (η:ℝ),0<η→η≤1→NativeSchwartz.LocalTest η f →
    ∀ L:OriginalLocalPair S e (fun n=>(he n).le),
      L.F=actualScaledReadF X e i f (fun n=>↑((e n)^(-a))) →
      L.G=actualScaledReadG X e i (actualConjugateSpaceTest f) (fun n=>↑((e n)^(-a))) →
      ∀ t:ℝ,0<t→ ∃ A:LocalReading G grade η b,
        A.op=(actualJointSpectrum U S e (fun n=>(he n).le) he).average η
          ((L.graph U S e (fun n=>(he n).le) he).effect t) f₀.f ∧
        ∃ (he0:0<(1:ℝ)) (hr:0<η),Nonempty (MeasurementOrbit grade pCut he0 hr 24 b
          ((actualJointSpectrum U S e (fun n=>(he n).le) he).moving A.op 1 η))

include hU he1 he0 w ha hp hC hK hF hG hStrict in
theorem actualGlobalPointBlocks_localSource (hLocal:ActualPhysicalLocalMeasurement X U e he i a G grade pCut f₀ b)
    {B:ℝ} (hB:0≤B)
    (hGrowth:∀ n j k:ℕ,‖(↑((e n)^(-a)):ℂ) • physicalPoint (X.fields.form i) (e n*(2+(j:ℝ)+k)) 0‖≤
      B*(1+(j:ℝ)+k)^d) :
    NativeSchwartz.LocalSource S e (fun n=>(he n).le)
      (fun f=>actualGlobalPointBlocks X e he (fun n=>↑((e n)^(-a))) i f d hB hGrowth)
      he U G grade pCut f₀ (fun x=>(actualPositiveWeight x).re) b := by
  intro f η hη hη' hf
  obtain ⟨hfc,hfs⟩:= actualDiamond_support η hη' f hf
  let g:=actualConjugateSpaceTest f
  have hgs:tsupport ⇑g⊆closedBall 0 4 := by
    rw [actualConjugateSpaceTest_tsupport f]
    exact hfs
  have hgc:HasCompactSupport (⇑g:Momentum→ℂ) := by
    change IsCompact (tsupport (⇑g:Momentum→ℂ))
    rw [actualConjugateSpaceTest_tsupport f]
    exact hfc
  have hfg (x:Momentum):g x=star (f x):=actualConjugateSpaceTest_apply f x
  obtain ⟨LL,hLF,hLG,hA⟩:=actualOriginalLocalPair_fromPhysicalPoint X U hU e he he1 he0 i f g hfc hgc hfg hfs hgs w
    ha p hp hC hK hF hG hStrict η hη
  refine ⟨LL,?_,hA,hLocal f η hη hη' hf LL hLF hLG⟩
  intro l n v
  rw [hLF]
  exact (actualGlobalPointBlocks_compact X e he (fun n=>↑((e n)^(-a))) i f d hB hGrowth hfc l 2 n v).symm

#print axioms XuGap.ActualUltraPreHilbert.ActualPhysicalLocalMeasurement
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlocks_localSource
end ActualUltraPreHilbert
end XuGap
