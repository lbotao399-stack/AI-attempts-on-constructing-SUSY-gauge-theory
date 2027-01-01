import Su2Construction.TimePair
import Su2Construction.TestSums

/-! Stability of the normalized reflected functional and of its negative
part. This estimates the change in a defect, not the defect itself. -/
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


variable {X Y : SourcePolynomial r} {m : ℝ}

theorem finiteTest.sub (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    finiteTest r μ (P-Q) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := g
  exact ⟨_,a.sub b⟩

theorem integral_sub (m : ℝ) (S : Set r.gaugeConfig) (h : finiteTest r μ P)
    (g : finiteTest r μ Q) :
    testIntegral r m (P-Q) S = testIntegral r m P S - testIntegral r m Q S := by
  exact (eq_sub_iff_add_eq).mpr (by rw [← test_add m S (h.sub g) g,sub_add_cancel])

theorem reflected_sub (r : FixedRegulator) (P Q : SourcePolynomial r) :
    reflected r (P-Q) = reflected r P - reflected r Q := by
  apply eq_sub_iff_add_eq.mpr
  rw [← reflected_add,sub_add_cancel]

theorem integral_difference (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    ‖testIntegral r m P S - testIntegral r m Q S‖ ≤ testNorm r μ (P-Q) := by
  rw [← integral_sub m S h g]
  exact (test_total hp ht hm S (h.sub g)).2.2

theorem pair_split (m : ℝ) (h : finiteTest r μ P) (g : finiteTest r μ Q)
    (u : finiteTest r μ X) (v : finiteTest r μ Y) :
    timePair r m P Q - timePair r m X Y =
      timePair r m (P-X) Q + timePair r m X (Q-Y) := by
  unfold timePair
  rw [← integral_sub m _ ((reflected_finite h).mul g) ((reflected_finite u).mul v),
    ← test_add m _ ((reflected_finite (h.sub u)).mul g) ((reflected_finite u).mul (g.sub v)),
    reflected_sub,sub_mul,mul_sub]
  congr 2
  abel

theorem pair_difference (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ P) (g : finiteTest r μ Q)
    (u : finiteTest r μ X) (v : finiteTest r μ Y) :
    ‖timePair r m P Q - timePair r m X Y‖ ≤
      testNorm r μ (P-X) * testNorm r μ Q + testNorm r μ X * testNorm r μ (Q-Y) := by
  rw [pair_split m h g u v]
  exact (norm_add_le _ _).trans (add_le_add (pairing_bound hp ht hm (h.sub u) g)
    (pairing_bound hp ht hm u (g.sub v)))

theorem defect_difference (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    |max 0 (-(timePair r m P P).re) - max 0 (-(timePair r m Q Q).re)| ≤
      testNorm r μ (P-Q) * (testNorm r μ P + testNorm r μ Q) := by
  rw [max_comm 0,max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [neg_sub_neg,abs_sub_comm,← Complex.sub_re,mul_add,
    mul_comm (testNorm r μ (P-Q)) (testNorm r μ Q)]
  exact (Complex.abs_re_le_norm _).trans (pair_difference hp ht hm h h g g)

end XuGap.Su2Construction
end
