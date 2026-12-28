import XuGap.ActualNativePositiveBroadMean
import XuGap.ActualEffectUniform
noncomputable section
open Filter Topology MeasureTheory Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth) (grade : Grading T.resolution.smooth)
variable (w : WardCore G grade) (p : EnergyCut (G.P 0) T.cut) {K : ℝ} (hk : 0≤K)
include w hk in
theorem actualEffect_uniform_fromPositiveKernel (f:ShortSeed (1/16)) :
    ∃ C:ℝ,0≤C ∧ ∀ {E r:ℝ} (he:0<E) (hr:0<r),r*E≤1→
      ∀ (Q:FieldGraph H) (t:ℝ) (A:LocalReading G grade r K),
      A.op=T.average r (Q.effect t) f.f →
      MeasurementOrbit grade p he hr 24 K (T.moving A.op E r) →
      (∃ D:ℝ,0≤D ∧ ∀ τ:ℝ,0<τ→∀ x:H,T.cut E x=x →
        (actualSpatialQuadratic T (Q.effect t) (actualPositiveFrequencyMeasure τ) x).re≤D*√τ*‖x‖^2) →
      ‖compressed (T.cut E) (Q.effect t)‖≤C*(r*E) := by
  obtain ⟨C,hC,h⟩ := actualEffect_uniform_measurement T G grade w p hk f
  refine ⟨C,hC,fun {E} {r} he hr hR Q t A hA o hPos=>?_⟩
  obtain ⟨D,hD,hB⟩ := hPos
  have hTail := actualEffect_shellTail T Q t E r he hr
    (fun x=>(actualPositiveWeight x).re) actualPositiveWeight_nonneg
    (Complex.continuous_re.comp actualPositiveWeight.continuous)
    (Complex.reCLM.integrable_comp actualPositiveWeight.integrable)
    actualPositiveWeight_zero centerTest.test (fun n=>actualNativePositiveBroadMean T (Q.effect t) hr hD hB n)
  exact h he hr hR Q t A hA o hTail

#print axioms XuGap.actualEffect_uniform_fromPositiveKernel
end XuGap