import ExactContacts.CutPrecision
import ExactContacts.SampleLinks

/-!
# Finite polynomial overlap in the original magnetic determinant integrals
-/

noncomputable section
namespace ExactContacts.Sampling

open scoped Matrix Matrix.L2OpNorm
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap ExactContacts.Marked
variable {n : ℕ} [NeZero n] {k d : ℕ} {β z r : ℝ} {A B : Op n} {U : Config n}
open XuGap.OriginalMeasure

def cutDifference (d : ℕ) (β z : ℝ) (p q : Point n) (U : Config n) :=
  Magnetic.gaugeDensity β U * chiralDifference (truncated d U) z p q

def cutEmpty (d : ℕ) (β z : ℝ) (U : Config n) :=
  Magnetic.gaugeDensity β U * boostedVac (truncated d U) z Fin.elim0

def mixedIntegral (d : ℕ) (β : ℝ) (p q : Point n) (z : ℝ) :=
  ∫ U, cutDifference d β z p q U ∂linkMeasure n

def cutIntegral (n : ℕ) [NeZero n] (d : ℕ) (β z : ℝ) :=
  ∫ U, cutEmpty d β z U ∂linkMeasure n

theorem continuous_probe (d : ℕ) (z : ℝ) (s : Fin k → Slot n) :
    Continuous (fun U => boostedVac (truncated d U) z s) := by
  have t := continuous_cut (n:=n) d
  have a : Continuous (fun U => oneSided (truncated d U) (boosted z s)) :=
    t.add (continuous_const.mul (continuous_const.sub t))
  exact a.matrix_det.norm.sqrt

theorem cut_empty_finite (d : ℕ) (β z : ℝ) : Integrable (cutEmpty d β z) (linkMeasure n) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ((LatticeDag.Periodic.gaugeDensity_continuous β).mul
    (continuous_probe d z Fin.elim0)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mixed_finite (d : ℕ) (β z : ℝ) (p q : Point n) :
    Integrable (cutDifference d β z p q) (linkMeasure n) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have t : Continuous (fun U => chiralDifference (truncated d U) z p q) :=
    (((continuous_probe d z (doubleRows p q)).sub
      (continuous_probe d z (singleRows p))).sub
      (continuous_probe d z (singleRows q))).add (continuous_probe d z Fin.elim0)
  exact ((LatticeDag.Periodic.gaugeDensity_continuous β).mul t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end ExactContacts.Sampling
