import XuGap.ActualEffectUniformPositiveKernel
import XuGap.ActualSameCoreMeasurementOrbit
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth) (grade : Grading T.resolution.smooth)
variable (w : WardCore G grade) (pCut : EnergyCut (G.P 0) T.cut)
variable (hP : ∀ j, IsTranslationGenerator T j (G.P j))
variable (hSpin : ∀ x z v,G.spin z (T.translate x v)=T.translate x (G.spin z v))
variable (hGrade : ∀ x v,grade.core (T.translate x v)=T.translate x (grade.core v))
include w pCut hP hSpin hGrade in
theorem actualSameCoreEffect_uniformPositive (f:ShortSeed (1/16)) :
    ∃ C:ℝ,0≤C ∧ ∀ {E r:ℝ} (_he :0<E) (_hr :0<r),r*E≤1→
      ∀ (F Fadj : Module.End ℂ T.resolution.smooth)
      (hF : ∀ x y:T.resolution.smooth,⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(Fadj y:H)⟫_ℂ)
      (_regF : EnergyRegular (actualN T) F) (_regG : EnergyRegular (actualN T) Fadj)
      (p : Bool) (_hPar : grade.core*F=if p then -(F*grade.core) else F*grade.core)
      (_hParG : grade.core*Fadj=if p then -(Fadj*grade.core) else Fadj*grade.core)
      (_hLocal : ActualSameCoreLocality T G r F Fadj p) (t:ℝ) (_ht :0<t),
      let Q:=actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF
      (∃ D:ℝ,0≤D ∧ ∀ τ:ℝ,0<τ→∀ x:H,T.cut E x=x →
        (actualSpatialQuadratic T (Q.effect t) (actualPositiveFrequencyMeasure τ) x).re≤D*Real.sqrt τ*‖x‖^2) →
      ‖compressed (T.cut E) (Q.effect t)‖≤C*(r*E) := by
  have hK : 0≤actualSlopeCost f.f := integral_nonneg fun _=>norm_nonneg _
  obtain ⟨C,hC,h⟩ := actualEffect_uniform_fromPositiveKernel T G grade w pCut hK f
  refine ⟨C,hC,fun {E} {r} he hr hR F Fadj hF regF regG p hPar hParG hLocal t ht hPos=>?_⟩
  let Q:=actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF
  let A:=actualSameCoreReading T G grade r hr f F Fadj hF regF regG hP hGrade p hPar hParG t ht
  have hA : A.op=T.average r (Q.effect t) f.f :=
    actualSameCoreReading_op T G grade r hr f F Fadj hF regF regG hP hGrade p hPar hParG t ht
  have o := actualSameCoreMeasurementOrbit T G grade r hr f F Fadj hF regF regG hP hSpin hGrade p hPar hParG hLocal E he t ht pCut
  rw [← hA] at o
  exact h he hr hR Q t A hA o hPos

#print axioms XuGap.actualSameCoreEffect_uniformPositive
end XuGap