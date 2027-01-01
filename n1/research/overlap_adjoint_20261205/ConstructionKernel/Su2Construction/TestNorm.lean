import Su2Construction.TestProducts

/-! Infima are over genuine presentations. The inequalities below
only require nonempty presentations for the inputs. -/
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

theorem presentation_bounds (h : Presentation r μ P s) : testNorm r μ P ≤ s :=
  csInf_le ⟨0, fun _ hh => Presentation.nonneg hh⟩ h

theorem test_nonneg (r : FixedRegulator) (μ : ℝ) (P : SourcePolynomial r) : 0 ≤ testNorm r μ P :=
  Real.sInf_nonneg fun _ h => Presentation.nonneg h

theorem test_congr (h : sameSource r P Q) : testNorm r μ P = testNorm r μ Q := by
  unfold testNorm
  congr 1
  exact Set.ext fun s => ⟨fun hp => Presentation.agree h hp,
    fun hq => Presentation.agree (fun U hu => (h U hu).symm) hq⟩

theorem test_zero (r : FixedRegulator) (μ : ℝ) : testNorm r μ 0 = 0 :=
  le_antisymm (presentation_bounds .zero) (test_nonneg r μ 0)

theorem le_test_mul (h : finiteTest r μ P) {K v : ℝ} (hk : 0 ≤ K)
    (hv : ∀ s, Presentation r μ P s → v ≤ K * s) : v ≤ K * testNorm r μ P := by
  rcases hk.eq_or_lt with he|hp
  · obtain ⟨s, hs⟩ := h
    simpa only [← he,zero_mul] using hv s hs
  rw [← div_le_iff₀' hp]
  exact le_csInf h fun s hs => (div_le_iff₀' hp).mpr (hv s hs)

theorem finiteTest.add (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    finiteTest r μ (P + Q) := by
  obtain ⟨_,hp⟩ := h
  obtain ⟨_,hq⟩ := g
  exact ⟨_,hp.add hq⟩

theorem finiteTest.mul (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    finiteTest r μ (P * Q) := by
  obtain ⟨_,hp⟩ := h
  obtain ⟨_,hq⟩ := g
  exact ⟨_,hp.mul hq⟩

theorem finiteTest.smul (h : finiteTest r μ P) (z : ℂ) :
    finiteTest r μ (z • P) := by
  obtain ⟨_,hp⟩ := h
  exact ⟨_,hp.smul z⟩

theorem test_triangle (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    testNorm r μ (P + Q) ≤ testNorm r μ P + testNorm r μ Q := by
  refine sub_le_iff_le_add.mp (le_csInf h fun s hs => sub_le_iff_le_add.mpr ?_)
  exact sub_le_iff_le_add'.mp (le_csInf g fun t ht =>
    sub_le_iff_le_add'.mpr (presentation_bounds (Presentation.add hs ht)))

theorem test_mul (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    testNorm r μ (P * Q) ≤ testNorm r μ P * testNorm r μ Q := by
  refine le_test_mul g (test_nonneg _ _ _) fun t ht => ?_
  rw [mul_comm]
  exact le_test_mul h ht.nonneg fun s hs => by rw [mul_comm]; exact presentation_bounds (hs.mul ht)

theorem test_smul_le (h : finiteTest r μ P) (z : ℂ) :
    testNorm r μ (z • P) ≤ ‖z‖ * testNorm r μ P :=
  le_test_mul h (norm_nonneg _) fun _ hs => presentation_bounds (hs.smul z)

theorem test_smul (h : finiteTest r μ P) (z : ℂ) :
    testNorm r μ (z • P) = ‖z‖ * testNorm r μ P := by
  by_cases hz : z = 0
  · simp [hz,test_zero]
  have a := test_smul_le (h.smul z) z⁻¹
  rw [inv_smul_smul₀ hz,norm_inv] at a
  exact le_antisymm (test_smul_le h z) ((le_inv_mul_iff₀ (norm_pos_iff.mpr hz)).mp a)

end XuGap.Su2Construction
end
