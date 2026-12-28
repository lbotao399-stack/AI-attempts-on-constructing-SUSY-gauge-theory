import D4Bridge.CanonicalAverage
import XuGap.ActualNativeD3Contract

/-! Bind the point transfer to the native generators and grading.
The local condition refers only to the graph built from the given label. -/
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
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (ha : FifthBound (X.fields.form a))

def NativeReadings (seed : ShortSeed (1/16)) (K : ℝ) : Prop :=
  ∀ f : SpaceTest, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ hf : LocalTest η f,
    let P := physicalPair X a e he hu ha hf
    ∀ t : ℝ, 0 < t → ∃ A : LocalReading (actualNativeSuperalgebra X e he U) (actualNativeGrading X e he U) η K,
      A.op = (actualJointSpectrum U S e (fun i => (he i).le) he).average η ((P.graph U S e (fun i => (he i).le) he).effect t) seed.f ∧
      ∃ (he0 : 0 < (1:ℝ)) (hr : 0 < η),
        Nonempty (MeasurementOrbit (actualNativeGrading X e he U) ((actualNativeSuperalgebra_generators X e he U 0).cutoff) he0 hr 24 K ((actualJointSpectrum U S e (fun i => (he i).le) he).moving A.op 1 η))

theorem native_data (hU : (U : Filter ℕ) ≤ atTop) (hz : Tendsto e atTop (𝓝 0))
    (w : WardLocality X.fields) (hv : VacuumSmall X a)
    (seed : ShortSeed (1/16)) {K : ℝ} (hk : 0 ≤ K)
    (measure : NativeReadings X a e U he hu ha seed K) :
    PhysicalData X a e U he hu ha := by
  have hMass : (∫ x,(actualPositiveWeight x).re) = 1 := by
    change (∫ x, Complex.reCLM (actualPositiveWeight x)) = 1
    rw [Complex.reCLM.integral_comp_comm actualPositiveWeight.integrable,actualPositiveWeight_mass]
    simp
  refine ⟨(actualNativeSuperalgebra X e he U),(actualNativeGrading X e he U),(actualNativeD3_contract X U e he).1,((actualNativeSuperalgebra_generators X e he U 0).cutoff),K,seed,
    fun x => (actualPositiveWeight x).re,hk,actualPositiveWeight_nonneg,
    Complex.continuous_re.comp actualPositiveWeight.continuous,
    Complex.reCLM.integrable_comp actualPositiveWeight.integrable,
    actualPositiveWeight_zero,hMass,?_⟩
  intro f η hη hη' hf
  exact ⟨canonical_average X a e U hU he hu hz w ha hv hη hη' hf,measure f η hη hη' hf⟩

#print axioms XuGap.NativeSchwartz.NativeReadings
#print axioms XuGap.NativeSchwartz.native_data
end XuGap.NativeSchwartz
