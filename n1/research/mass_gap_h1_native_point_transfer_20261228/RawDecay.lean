import D4Bridge.RawPair
import D4Bridge.PointZero

/-!
# Native point decay from untested energy rectangles

The short-test hypotheses refer to an adjoint pair of original smooth
domain actions. Only the forward compression identity is needed. The
source average and the local measurement of the resulting graph are
separate physical inputs.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    {C : ℝ} {p : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D C p)

variable (U : Ultrafilter ℕ)
variable (G : Superalgebra (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (grade : Grading (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (w : WardCore G grade)
    (cut : EnergyCut (G.P 0) (actualJointSpectrum U S e (fun i => (he i).le) he).cut) {K : ℝ} (hk : 0 ≤ K)
    (seed : ShortSeed (1/16)) (h : Momentum → ℝ)
    (hh : ∀ x, 0 ≤ h x) (hc : Continuous h) (hi : Integrable h)
    (h0 : 0 < h 0) (hm : (∫ x,h x)=1)



def ShortOrigin (he : ∀ i, 0 < e i) (hD : Raw S e D C p)
    (G : Superalgebra (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (grade : Grading (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (cut : EnergyCut (G.P 0) (actualJointSpectrum U S e (fun i => (he i).le) he).cut)
    (K : ℝ) : Prop :=
  ∀ a : SpaceTest, ∀ η : ℝ, 0 < η → η ≤ 1 → LocalTest η a →
    ∃ (F B : ℕ → Module.End ℂ S.resolution.smooth)
      (formal : ∀ (i : ℕ) (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ = ⟪(x:H),(B i y:H)⟫_ℂ)
      (hF : Identifies S e D a F),
      let L := realizedPair S e D a F he hD B formal hF
      L.sourceAverage U S e (fun i => (he i).le) h η ∧
      ∀ t : ℝ, 0 < t → ∃ A : LocalReading G grade η K,
        A.op = (actualJointSpectrum U S e (fun i => (he i).le) he).average η
          ((L.graph U S e (fun i => (he i).le) he).effect t) seed.f ∧
        ∃ (he0 : 0 < (1:ℝ)) (hr : 0 < η),
          Nonempty (MeasurementOrbit grade cut he0 hr 24 K
            ((actualJointSpectrum U S e (fun i => (he i).le) he).moving A.op 1 η))

include w hk hh hc hi h0 hm in
theorem raw_decay (hD : Raw S e D C p)
    (hs : ShortOrigin S e D U seed h he hD G grade cut K) :
    Tendsto (fun i => ‖D 1 1 i‖) (U : Filter ℕ) (𝓝 0) := by
  have src : LocalSource S e (fun i => (he i).le) (blocks S e D he hD) he U G grade cut seed h K := by
    intro a η hη hη' ha
    obtain ⟨F,B,formal,hF,hL⟩ := hs a η hη hη' ha
    exact ⟨realizedPair S e D a F he hD B formal hF,fun l i => hF l 2 i,hL⟩
  have hlow := original_decay S e (fun i => (he i).le) _ D he U G grade w cut hk seed h
    hh hc hi h0 hm (raw_tested S e D he hD) src
  have eq (i : ℕ) : S.cut (e i) * D 1 1 i * S.cut (e i) = D 1 1 i := by
    have l := hD.1 (le_refl 1) 1 i
    have r := hD.2.1 1 (le_refl 1) i
    simp only [Nat.cast_one,mul_one] at l r
    rw [l,r]
  simpa only [eq] using hlow

#print axioms XuGap.NativeSchwartz.ShortOrigin
#print axioms XuGap.NativeSchwartz.raw_decay
end XuGap.NativeSchwartz
