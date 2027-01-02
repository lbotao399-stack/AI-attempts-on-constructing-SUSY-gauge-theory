import Su2Construction.SmearData
import Su2Construction.InvariantData

/-! Finite words at arbitrary integer times and absolutely summable
coefficients. Convergence holds in the projective norm. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

open Torus

structure SmearLaw (r : FixedRegulator) : Prop where
  double_period (P : SourcePolynomial r) :
      timeShift r ((2*r.geometry.n:ℕ):ℤ) P = P
  residue {k : ℕ} (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
      timeWord r F (fun j => (windClass r.geometry.n t j).val) = timeWord r F t
  word {μ : ℝ} {k : ℕ} (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ)
      (h : ∀ j, finiteTest r μ (F j)) :
      finiteTest r μ (timeWord r F t) ∧
        testNorm r μ (timeWord r F t) ≤ ∏ j, testNorm r μ (F j)
  adjoint {k : ℕ} (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
      reflected r (timeWord r F t) =
        timeWord r (fun i => reflected r (F i.rev)) (fun i => -t i.rev)
  translate {k : ℕ} (s : ℤ) (F : Fin k → SourcePolynomial r)
      (t : Fin k → ℤ) :
      timeShift r s (timeWord r F t) = timeWord r F (fun i => s + t i)
  bound {μ : ℝ} {k : ℕ} {F : Fin k → SourcePolynomial r} {h : (Fin k → ℤ) → ℂ} (hF : ∀ j, finiteTest r μ (F j)) (hh : Summable (fun j => ‖h j‖)) :
      finiteTest r μ (smearTime r F h) ∧
        testNorm r μ (smearTime r F h) ≤ (∑' j, ‖h j‖) * ∏ j, testNorm r μ (F j)
  difference {μ : ℝ} {k : ℕ} {F : Fin k → SourcePolynomial r} {h g : (Fin k → ℤ) → ℂ} (hF : ∀ j, finiteTest r μ (F j))
      (hh : Summable (fun j => ‖h j‖)) (hg : Summable (fun j => ‖g j‖)) :
      testNorm r μ (smearTime r F h - smearTime r F g) ≤
        (∑' j, ‖h j - g j‖) * ∏ j, testNorm r μ (F j)
  limit {μ : ℝ} {k : ℕ} {F : Fin k → SourcePolynomial r} {h : (Fin k → ℤ) → ℂ} (hF : ∀ j, finiteTest r μ (F j)) (hh : Summable (fun j => ‖h j‖)) :
      Tendsto (fun S : Finset (Fin k → ℤ) =>
        testNorm r μ ((∑ t ∈ S, h t • timeWord r F t) - smearTime r F h)) atTop (𝓝 0)
  read {μ : ℝ} {k : ℕ} {F : Fin k → SourcePolynomial r} {h : (Fin k → ℤ) → ℂ} (m : ℝ) (S : Set r.gaugeConfig) (hF : ∀ j, finiteTest r μ (F j))
      (hh : Summable (fun j => ‖h j‖)) :
      HasSum (fun t => h t * testIntegral r m (timeWord r F t) S)
        (testIntegral r m (smearTime r F h) S)
  invariant {k : ℕ} {F : Fin k → SourcePolynomial r} (hF : ∀ j, invariantSource r (F j)) (h : (Fin k → ℤ) → ℂ) :
      invariantSource r (smearTime r F h)
  reflection {k : ℕ} (F : Fin k → SourcePolynomial r)
      (h : (Fin k → ℤ) → ℂ) :
      reflected r (smearTime r F h) =
        ∑ i : Fin k → Fin (2*r.geometry.n), star (windWeight (windClass r.geometry.n) h i) •
          timeWord r (fun j => reflected r (F j.rev)) (fun j => -((i j.rev).val : ℤ))
  shift {k : ℕ} (s : ℤ) (F : Fin k → SourcePolynomial r)
      (h : (Fin k → ℤ) → ℂ) :
      timeShift r s (smearTime r F h) =
        ∑ i : Fin k → Fin (2*r.geometry.n), windWeight (windClass r.geometry.n) h i •
          timeWord r F (fun j => s + (i j).val)

end XuGap.Su2Construction
end
