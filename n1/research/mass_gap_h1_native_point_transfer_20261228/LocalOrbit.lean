import D4Bridge.PhysicalLocality
import XuGap.ActualSameCoreMeasurementOrbit

/-! Energy order one on the two native rows suffices for the measurements
of the actual graph. A fixed seed works simultaneously for the whole family. -/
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
def RegularRows : Prop :=
  ∀ f : SpaceTest, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ hf : LocalTest η f,
    let P := physicalPair X a e he hu ha hf
    EnergyRegular (actualN (actualJointSpectrum U S e (fun i => (he i).le) he)) (P.act U S e (fun i => (he i).le) he) ∧
      EnergyRegular (actualN (actualJointSpectrum U S e (fun i => (he i).le) he)) (P.back U S e (fun i => (he i).le) he)

theorem local_orbit (w : WardLocality X.fields) (reg : RegularRows X a e U he hu ha)
    (seed : ShortSeed (1/16)) :
    NativeReadings X a e U he hu ha seed (actualSlopeCost seed.f) := by
  intro f η hη hη' hf
  dsimp only
  intro t ht
  let P := physicalPair X a e he hu ha hf
  let T := (actualJointSpectrum U S e (fun i => (he i).le) he)
  let g := (actualNativeGrading X e he U)
  let G := (actualNativeSuperalgebra X e he U)
  let A := P.act U S e (fun i => (he i).le) he
  let B := P.back U S e (fun i => (he i).le) he
  let p := X.fields.parity a
  have adj := P.adjoint U S e (fun i => (he i).le) he
  have hP := (actualNativeD3_contract X U e he).2.1
  have hΓ := grade_moves X e U he
  have hq := spin_moves X e U he
  have h := physical_parity X a e U he hu ha hf
  have hR := reg f η hη hη' hf
  have hl := physical_locality X a e U he hu ha hf w
  let R := actualSameCoreReading T G g η hη seed A B adj hR.1 hR.2 hP hΓ p h.1 h.2 t ht
  exact ⟨R,rfl,zero_lt_one,hη,⟨actualSameCoreMeasurementOrbit T G g η hη seed A B
    adj hR.1 hR.2 hP hq hΓ p h.1 h.2 hl 1 zero_lt_one t ht ((actualNativeSuperalgebra_generators X e he U 0).cutoff)⟩⟩

def unitSeed : ShortSeed (1/16) := bumpSeed ⟨1/32,1/16,by norm_num,by norm_num⟩ le_rfl

theorem seed_bound : 0 ≤ actualSlopeCost unitSeed.f :=
  integral_nonneg fun _ => norm_nonneg _

#print axioms XuGap.NativeSchwartz.RegularRows
#print axioms XuGap.NativeSchwartz.local_orbit
#print axioms XuGap.NativeSchwartz.unitSeed
#print axioms XuGap.NativeSchwartz.seed_bound
end XuGap.NativeSchwartz
