import XuGap.ActualEffectUniform
import XuGap.ActualPointReadZero
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth) (grade : Grading T.resolution.smooth)
variable (w : WardCore G grade) (p : EnergyCut (G.P 0) T.cut) {K : ℝ} (hk : 0 ≤ K)
include w hk in
theorem actualOriginalPoint_zero (f : ShortSeed (1/16))
    (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x) (hc : Continuous h) (hi : Integrable h) (h0 : 0 < h 0)
    (v : T.resolution.smooth) (Y : H) (M : ℝ) (hM : 0 ≤ M)
    (hApprox : ∀ η ε : ℝ, 0 < η → η ≤ 1 → 0 < ε →
      ∃ (F Fadj : Module.End ℂ T.resolution.smooth)
        (hF : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(Fadj y:H)⟫_ℂ),
        ‖Y-T.cut 1 (F v)‖≤ε ∧ ‖F v‖≤M+ε ∧
        ∀ t : ℝ, 0 < t →
          let Q := actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF
          (∃ A : LocalReading G grade η K,
            A.op=T.average η (Q.effect t) f.f ∧
            ∃ (he : 0 < (1:ℝ)) (hr : 0 < η),
              Nonempty (MeasurementOrbit grade p he hr 24 K (T.moving A.op 1 η))) ∧
          (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
            ∀ x : H, T.cut 1 x=x →
            (∫ y, actualBroadWeight h n y*
              (actualSpatialMatrix T (Q.effect t) x (splitPosition (η • shellShift τ y))).re) ≤ C*Real.sqrt τ*‖x‖^2)) :
    Y=0 := by
  obtain ⟨C,hC,hMeasure⟩ := actualEffect_uniform_measurement T G grade w p hk f
  apply actualPointRead_zero T v Y M C hM hC
  intro η ε hη hη' hε
  obtain ⟨F,Fadj,hF,herr,hNorm,hSupport⟩ := hApprox η ε hη hη' hε
  refine ⟨F,Fadj,hF,herr,hNorm,?_⟩
  intro t ht
  let Q := actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF
  obtain ⟨⟨A,hA,he,hr,⟨o⟩⟩,hAvg⟩ := hSupport t ht
  have hTail := actualEffect_shellTail T Q t 1 η he hr h hp hc hi h0 centerTest.test hAvg
  simpa using hMeasure he hr (by simpa using hη') Q t A hA o hTail
#print axioms XuGap.actualOriginalPoint_zero
end XuGap
