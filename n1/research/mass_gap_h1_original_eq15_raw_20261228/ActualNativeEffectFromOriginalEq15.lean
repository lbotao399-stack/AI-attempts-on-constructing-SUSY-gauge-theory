import XuGap.ActualOriginalColumnTailFromRows
import XuGap.ActualNativeOrbitSquareIntegrable
import XuGap.ActualOriginalSquareAverage
import XuGap.ActualNativeEffectTrueCut
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (F G : ℕ→Module.End ℂ S.resolution.smooth)
variable (HF : OriginalRowModel S e hp F) (HG : OriginalRowModel S e hp G)
variable (hFG : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(G i v:H)⟫_ℂ)

def actualOriginalRowBlocks (A : ℕ→Module.End ℂ S.resolution.smooth)
    (HA : OriginalRowModel S e hp A) : NativeCutBlocks S e :=
  actualOriginalNativeBlocks S e (fun i=>(hp i).le) A HA.bounds.1 HA.bounds.2

def actualOriginalNativeField (A : ℕ→Module.End ℂ S.resolution.smooth)
    (HA : OriginalRowModel S e hp A) :
    Module.End ℂ (actualJointSpectrum U S e (fun i=>(hp i).le) hp).resolution.smooth :=
  nativeFieldAct U S e (fun i=>(hp i).le) hp (actualOriginalRowBlocks S e hp A HA) HA.degree HA.rows

include hFG in
omit [CompleteSpace H] in
theorem actualOriginalNativeField_formal (x y : (actualJointSpectrum U S e (fun i=>(hp i).le) hp).resolution.smooth) :
    ⟪(actualOriginalNativeField U S e hp F HF x:Hilbert U S e (fun i=>(hp i).le)),(y:Hilbert U S e (fun i=>(hp i).le))⟫_ℂ =
      ⟪(x:Hilbert U S e (fun i=>(hp i).le)),(actualOriginalNativeField U S e hp G HG y:Hilbert U S e (fun i=>(hp i).le))⟫_ℂ := by
  exact nativeRapid_formal U S e (fun i=>(hp i).le) hp
    (actualOriginalRowBlocks S e hp F HF) (actualOriginalRowBlocks S e hp G HG)
    HF.degree HG.degree HF.rows HG.rows (originalNativeBlock_formal S e F G hFG) x y

include hFG in
theorem actualNativeEffect_positive_fromOriginal (m:ℕ) (t:ℝ) (ht : 0<t)
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ] (c : ℝ)
    (hOriginal : ∀ u:ActualUltraPreHilbert U S e (fun i=>(hp i).le),
      (∀ i,S.cut (e i*(m+1:ℕ)) (u.seq.val i)=u.seq.val i) →
      ∀ᶠ i in (U:Filter ℕ),
        (∫ z,‖originalUncutColumn S e G (m+1) i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i))‖^2 ∂μ)≤c*‖u.seq.val i‖^2)
    (x:Hilbert U S e (fun i=>(hp i).le)) (hx : (actualJointSpectrum U S e (fun i=>(hp i).le) hp).cut m x=x) :
    let T:=actualJointSpectrum U S e (fun i=>(hp i).le) hp
    let A:=(actualFieldGraph T.resolution.smooth (actualOriginalNativeField U S e hp F HF)
      (actualOriginalNativeField U S e hp G HG) T.resolution.dense
      (actualOriginalNativeField_formal U S e hp F G HF HG hFG)).effect t
    0≤(actualSpatialQuadratic T A μ x).re ∧ (actualSpatialQuadratic T A μ x).re≤c/t^2*‖x‖^2 := by
  obtain ⟨C,hC,hNorm⟩ := originalNativeColumn_uniform S e hp G HG.bounds.1 HG.bounds.2 (m+1)
  obtain ⟨K,hK,hTail⟩ := actualOriginalColumn_tail_fromRows S e hp G HG (m+1) C hNorm
  apply nativeEffect_trueCut_bound U S e (fun i=>(hp i).le) hp m
    (actualOriginalNativeField U S e hp F HF) (actualOriginalNativeField U S e hp G HG)
    (actualOriginalNativeField_formal U S e hp F G HF HG hFG) t ht μ c _ x hx
  intro u hu
  refine ⟨actualNativeOrbit_square_integrable U S e (fun i=>(hp i).le) hp
    (actualOriginalRowBlocks S e hp G HG) HG.degree HG.rows (m+1) u hu μ,?_⟩
  exact (actualOriginalSquareAverage U S e (fun i=>(hp i).le) hp F G hFG
    HF.bounds.1 HF.bounds.2 HG.bounds.1 HG.bounds.2 HF.degree HG.degree HF.rows HG.rows
    (m+1) u hu C K c hC hK hNorm hTail μ (hOriginal u hu)).2

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalNativeField_formal
#print axioms XuGap.ActualUltraPreHilbert.actualNativeEffect_positive_fromOriginal
end ActualUltraPreHilbert
end XuGap