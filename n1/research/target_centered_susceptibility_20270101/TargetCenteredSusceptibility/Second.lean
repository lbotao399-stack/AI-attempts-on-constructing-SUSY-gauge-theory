import TargetCenteredSusceptibility.Shift

/-! The contact coefficient from the first two unshifted moments. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassTarget
open Paper Matrix MeasureTheory Polynomial
open scoped BigOperators
noncomputable section
variable {N : ℕ+}

/-- The scalar polynomial identity for the second coefficient. -/
def NativeSecondJet (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : Prop :=
  actualShiftSecond N β c =
    (DoubledMassJet.negScalarJet (6*(Fintype.card (Lattice N) : ℂ)) *
      DoubledMassJet.additiveJet (6*(Fintype.card (Lattice N) : ℂ))
        (actualCenterSecond N β c)).coeff 2

/-- The correction at fixed bare coupling with the same vacuum denominator. -/
theorem targetCenterSecond_eq (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (h : NativeSecondJet N β c) :
    actualCenterSecond N β c = actualShiftSecond N β c +
      3*(Fintype.card (Lattice N) : ℂ) := by
  unfold NativeSecondJet at h
  rw [h]
  exact DoubledMassJet.literalSixVolumeShift _ _

/-- A direct version with the two raw moments given separately. -/
theorem targetCenterFromRawJets (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (hz : vacuumZ N β c ≠ 0)
    (h0 : Integrable (nativeDensity β c (1 : Grassmann N)) (gaugeMeasure (N*2)))
    (h1 : Integrable (nativeDensity β c (bareAddMark N)) (gaugeMeasure (N*2)))
    (h2 : Integrable (nativeDensity β c ((1/2 : ℂ) • (bareAddMark N)^2))
      (gaugeMeasure (N*2)))
    (hfirst : rawAddFirst N β c = 6*(Fintype.card (Lattice N) : ℂ))
    (hsecond : rawAddSecond N β c =
      ((6*Fintype.card (Lattice N)).choose 2 : ℂ) + actualCenterSecond N β c) :
    actualCenterSecond N β c = actualShiftSecond N β c +
      3*(Fintype.card (Lattice N) : ℂ) := by
  rw [nativeShiftExpansion N β c hz h0 h1 h2, hfirst, hsecond,
    DoubledMassJet.choose_two_complex]
  push_cast
  ring

/-- Read the coefficient on the grid and bare coupling of the array. The vacuum and the field mixing matrix are separate objects. -/
def arrayCenterSecond {c : SU2 → ℝ} {p : ℕ → ℝ}
    {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (_ : TargetReconstruction.OneArray c p N β e) (m n : ℕ) : ℂ :=
  actualCenterSecond (N m n) (β m n) c

end
end DoubledMassTarget
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassTarget.NativeSecondJet
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.targetCenterSecond_eq
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.targetCenterFromRawJets
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.arrayCenterSecond
