import XuGap.RotationSmear
import XuGap.TimelikeOdd

/-!
# The fixed unit-energy point vector in the strict interior estimate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : ShortSeed 1) (hi : X.fields.parity i = true)
variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

variable (f : ContDiffBump (0:ℝ)) (hf : 4*1*f.rOut ≤ 1)
def ContinuumSector.oddInterior (hi : X.fields.parity i = true)
    (hc : ∀ p, Continuous fun g => X.action.momentum g p) (f : ContDiffBump (0:ℝ))
    (hf : 4*1*f.rOut ≤ 1) : InteriorFrame H where
  T := S.spatialAt 1
  R := 24
  b := originOp (X.fields.form i) 1 X.fields.vacuum
  v := X.oddColumn unitScale i (timeBump f) X.fields.vacuum
  w := X.oddColumn unitScale (X.fields.conjugate i) (timeBump f) X.fields.vacuum
  orbit := (ContinuumSector.odd_orbit (bumpSeed f (r := 1) (by linarith)) hi hc).some
  flow := (S.oddCuts X.ground unitScale).forward
  f := f
  short := hf
  smear := X.spatial_smear i f
  subset := S.spatial_subset_apply
  comm s hs t x := by
    rw [S.spatial_event,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply]
    exact congrArg (fun D : H →L[ℂ] H => D x)
      (S.borel_commute (spectralEvent_bounded hs)
        ((scaledClock unitScale 0).phase_bounded t)).eq

include hi hc in
theorem ContinuumSector.interior_point :
    Tendsto (fun E => ‖(S.spatialAt 1).P (boostedInterior E)
      (originOp (X.fields.form i) 1 X.fields.vacuum)‖ / E) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,hb⟩ := exists_short_time 1 zero_le_one
  exact (ContinuumSector.oddInterior hi hc b hb).strict

#print axioms XuGap.ContinuumSector.interior_point

end XuGap
