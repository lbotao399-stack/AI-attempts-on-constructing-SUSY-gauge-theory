import Su2Construction.TimeSmear

/-! Reading a smeared word gives the absolutely convergent sum of the
original integrals on every event, including at zero mass. -/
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

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable {F : Fin k → SourcePolynomial r} {h g : (Fin k → ℤ) → ℂ}


variable {I : Type}

theorem test_integral_sum (m : ℝ) (S : Set r.gaugeConfig) (A : Finset I)
    (X : I → SourcePolynomial r) (hX : ∀ i, finiteTest r μ (X i)) :
    testIntegral r m (∑ i ∈ A, X i) S = ∑ i ∈ A, testIntegral r m (X i) S := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [testIntegral,testDensity]
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,test_add m S (hX i)
      (test_sum A X (fun j _ => hX j)).1,ih]

theorem smear_read (m : ℝ) (S : Set r.gaugeConfig) (hF : ∀ j, finiteTest r μ (F j))
    (hh : Summable (fun j => ‖h j‖)) :
    HasSum (fun t => h t * testIntegral r m (timeWord r F t) S)
      (testIntegral r m (smearTime r F h) S) := by
  rw [smearTime,test_integral_sum (μ:=μ) m S _ _ (fun i =>
    (time_word_bound F _ hF).1.smul _)]
  simp only [test_linear]
  simpa only [word_residue] using wind_sum (windClass r.geometry.n) hh
    (fun i => testIntegral r m (timeWord r F (fun j => (i j).val)) S)

theorem invariantSource.sum (A : Finset I) (X : I → SourcePolynomial r)
    (hX : ∀ i, invariantSource r (X i)) : invariantSource r (∑ i ∈ A, X i) := by
  classical
  induction A using Finset.induction_on with
  | empty => intro g U _; simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact (hX i).add ih

theorem smear_invariant (hF : ∀ j, invariantSource r (F j)) (h : (Fin k → ℤ) → ℂ) :
    invariantSource r (smearTime r F h) :=
  invariantSource.sum _ _ (fun _ => (time_word_invariant F _ hF).smul _)

theorem reflect_sum (A : Finset I) (X : I → SourcePolynomial r) :
    reflected r (∑ i ∈ A, X i) = ∑ i ∈ A, reflected r (X i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simpa using reflected_smul r 0 (1 : SourcePolynomial r)
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,reflected_add,ih]

theorem smear_reflected (r : FixedRegulator) (F : Fin k → SourcePolynomial r)
    (h : (Fin k → ℤ) → ℂ) :
    reflected r (smearTime r F h) =
      ∑ i : Fin k → Fin (2*r.geometry.n), star (windWeight (windClass r.geometry.n) h i) •
        timeWord r (fun j => reflected r (F j.rev)) (fun j => -((i j.rev).val : ℤ)) := by
  simp only [smearTime,reflect_sum,reflected_smul,reflected_word]

theorem shift_word (r : FixedRegulator) (s : ℤ) (F : Fin k → SourcePolynomial r)
    (t : Fin k → ℤ) :
    timeShift r s (timeWord r F t) = timeWord r F (fun i => s + t i) := by
  induction k with
  | zero =>
    funext U
    simp [timeWord,timeShift,moveSource]
  | succ k ih =>
    have he (A B : SourcePolynomial r) :
        timeShift r s (A * B) = timeShift r s A * timeShift r s B := by
      funext U
      simp [timeShift,moveSource]
    rw [timeWord,List.ofFn_succ,List.prod_cons,he,time_add,timeWord,List.ofFn_succ,List.prod_cons]
    exact congrArg (_ * ·) (ih (fun i => F i.succ) (fun i => t i.succ))

theorem shift_smear (r : FixedRegulator) (s : ℤ) (F : Fin k → SourcePolynomial r)
    (h : (Fin k → ℤ) → ℂ) :
    timeShift r s (smearTime r F h) =
      ∑ i : Fin k → Fin (2*r.geometry.n), windWeight (windClass r.geometry.n) h i •
        timeWord r F (fun j => s + (i j).val) := by
  have he {J : Type} (A : Finset J) (X : J → SourcePolynomial r) (z : J → ℂ) :
      timeShift r s (∑ i ∈ A, z i • X i) = ∑ i ∈ A, z i • timeShift r s (X i) := by
    funext U
    simp [timeShift,moveSource,Finset.sum_apply]
  rw [smearTime,he]
  simp only [shift_word]

end XuGap.Su2Construction
end
