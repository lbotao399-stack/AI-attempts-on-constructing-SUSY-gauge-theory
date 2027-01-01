import Su2Construction.TimeAction

/-! Hermiticity and the volume-uniform massive bound. No positivity
hypothesis is inserted in the Hermitian form. -/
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

variable (r : FixedRegulator) (m : ℝ)

theorem move_density (τ : Move r.geometry.n) (P : SourcePolynomial r) (U : r.gaugeConfig) :
    testDensity r m (moveSource r τ P) U = testDensity r m P (τ.cfg U) := by
  rw [testDensity,testDensity,τ.density_cfg]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h]
  rw [moveSource,τ.field U r.geometry.even h]

theorem mirror_density (P : SourcePolynomial r) (U : r.gaugeConfig) :
    testDensity r m (mirrorSource r P) U = star (testDensity r m P (rcfg 3 U)) := by
  rw [testDensity,testDensity,density_rcfg,star_mul',show star (gaugeDensity r.beta U:ℂ) =
    (gaugeDensity r.beta U:ℂ) from Complex.conj_ofReal _]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h]
  rw [mirrorSource,mirrorRow,mirror_field _ U r.geometry.even h]

theorem move_integral (τ : Move r.geometry.n) (P : SourcePolynomial r) :
    testIntegral r m (moveSource r τ P) Set.univ = testIntegral r m P Set.univ := by
  simp only [testIntegral,Measure.restrict_univ,integral_div,move_density]
  rw [τ.integral_cfg]

theorem reflection_integral (P : SourcePolynomial r) :
    testIntegral r m (reflected r P) Set.univ = star (testIntegral r m P Set.univ) := by
  rw [reflected,timeShift,move_integral]
  simp only [testIntegral,Measure.restrict_univ,integral_div,mirror_density,star_div₀]
  rw [← massZ_cast,show star (massZ r m : ℂ) = (massZ r m : ℂ) from Complex.conj_ofReal _]
  have h := integral_rcfg (n := r.geometry.n) 3 (fun U => star (testDensity r m P U))
  rw [h]
  exact congrArg (· / (massZ r m : ℂ)) (integral_conj (f := testDensity r m P))

theorem pairing_adjoint (P Q : SourcePolynomial r) :
    timePair r m P Q = star (timePair r m Q P) := by
  rw [timePair,timePair,← reflection_integral,reflected_mul,reflected_twice]

theorem pairing_real (P : SourcePolynomial r) :
    (timePair r m P P).im = 0 := by
  have h := congrArg Complex.im (pairing_adjoint r m P P)
  rw [Complex.star_def,Complex.conj_im] at h
  linarith

theorem pairing_scalar (P Q : SourcePolynomial r) (z w : ℂ) :
    timePair r m (z • P) (w • Q) = star z * w * timePair r m P Q := by
  rw [timePair,reflected_smul,smul_mul_assoc,mul_smul_comm,smul_smul,test_linear]
  rfl

variable {r m} {P Q : SourcePolynomial r}

theorem pairing_sum {P Q V W : SourcePolynomial r}
    (h : finiteTest r μ P) (g : finiteTest r μ Q) (a : finiteTest r μ V) (b : finiteTest r μ W) :
    timePair r m (P+Q) (V+W) = (timePair r m P V + timePair r m P W) +
      (timePair r m Q V + timePair r m Q W) := by
  unfold timePair
  rw [reflected_add,add_mul,test_add _ _ ((reflected_finite h).mul (a.add b))
    ((reflected_finite g).mul (a.add b)),mul_add,mul_add,
    test_add _ _ ((reflected_finite h).mul a) ((reflected_finite h).mul b),
    test_add _ _ ((reflected_finite g).mul a) ((reflected_finite g).mul b)]

theorem pairing_bound (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    ‖timePair r m P Q‖ ≤ testNorm r μ P * testNorm r μ Q := by
  have hq := test_product_bound hp ht hm Set.univ (reflected_finite h) g
  rw [reflected_isometry] at hq
  exact hq

theorem pairing_defect (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ P) :
    0 ≤ max 0 (-(timePair r m P P).re) ∧
      max 0 (-(timePair r m P P).re) ≤ testNorm r μ P ^ 2 := by
  refine ⟨le_max_left _ _,max_le (sq_nonneg _) ?_⟩
  rw [sq]
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (pairing_bound hp ht hm h h))

end XuGap.Su2Construction
end
