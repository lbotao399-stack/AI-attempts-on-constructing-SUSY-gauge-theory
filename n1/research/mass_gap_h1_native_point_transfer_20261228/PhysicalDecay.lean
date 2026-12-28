import D4Bridge.FieldPair
import D4Bridge.RawDecay

/-!
# The fifth-power ratio for an original continuum field

Only the average of the original adjoint column and local readings
of the graph effects remain at the short-test step. The field, its
adjoint and every finite compression come from the original sector.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)

variable (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (ha : FifthBound (X.fields.form a))
variable (G : Superalgebra (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (grade : Grading (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (w : WardCore G grade)
    (cut : EnergyCut (G.P 0) (actualJointSpectrum U S e (fun i => (he i).le) he).cut) {K : ℝ} (hk : 0 ≤ K)
    (seed : ShortSeed (1/16)) (h : Momentum → ℝ)
    (hh : ∀ x, 0 ≤ h x) (hc : Continuous h) (hi : Integrable h)
    (h0 : 0 < h 0) (hm : (∫ x,h x)=1)



/-- The two remaining local inputs for the actual rescaled field. -/
def PhysicalInput (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (ha : FifthBound (X.fields.form a))
    (G : Superalgebra (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (grade : Grading (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth)
    (cut : EnergyCut (G.P 0) (actualJointSpectrum U S e (fun i => (he i).le) he).cut)
    (K : ℝ) : Prop :=
  ∀ f : SpaceTest, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ hf : LocalTest η f,
    let P := physicalPair X a e he hu ha hf
    P.sourceAverage U S e (fun i => (he i).le) h η ∧
    ∀ t : ℝ, 0 < t → ∃ A : LocalReading G grade η K,
      A.op = (actualJointSpectrum U S e (fun i => (he i).le) he).average η
        ((P.graph U S e (fun i => (he i).le) he).effect t) seed.f ∧
      ∃ (he0 : 0 < (1:ℝ)) (hr : 0 < η),
        Nonempty (MeasurementOrbit grade cut he0 hr 24 K
          ((actualJointSpectrum U S e (fun i => (he i).le) he).moving A.op 1 η))

theorem physical_source (hs : PhysicalInput X a e U seed h he hu ha G grade cut K) :
    ShortOrigin S e (fifthArray S e (X.fields.form a)) U seed h he
      (fifth_raw S e (X.fields.form a) he hu ha.growth.choose_spec.choose_spec) G grade cut K := by
  intro f η hη hη' hf
  exact ⟨fun i => (X.fields.smear a (fifthTest (he i) f)).act,
    fun i => (X.fields.smear a (fifthTest (he i) f)).back,
    fun i => (X.fields.smear a (fifthTest (he i) f)).formal,
    physical_identifies X a e he hf, hs f η hη hη' hf⟩

include w hk hh hc hi h0 hm in
theorem physical_decay (hs : PhysicalInput X a e U seed h he hu ha G grade cut K) :
    Tendsto (fun i => ‖originOp (X.fields.form a) (e i)‖ / (e i)^5)
      (U : Filter ℕ) (𝓝 0) := by
  have hraw := raw_decay S e (fifthArray S e (X.fields.form a)) he U
    G grade w cut hk seed h hh hc hi h0 hm _
    (physical_source X a e U he hu ha G grade cut seed h hs)
  exact hraw.congr' (Eventually.of_forall (fifth_norm X a e he))

#print axioms XuGap.NativeSchwartz.PhysicalInput
#print axioms XuGap.NativeSchwartz.physical_source
#print axioms XuGap.NativeSchwartz.physical_decay
end XuGap.NativeSchwartz
