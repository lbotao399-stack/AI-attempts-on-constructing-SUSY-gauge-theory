import ExactContacts.CutDensities

/-!
# Integrated bounds for the four-term difference and unmarked determinant
-/

noncomputable section
namespace ExactContacts.Sampling

open scoped Matrix Matrix.L2OpNorm
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap ExactContacts.Marked
variable {n : ℕ} [NeZero n] {k d : ℕ} {β z r : ℝ} {A B : Op n} {U : Config n}
open XuGap.OriginalMeasure
variable {ε q : ℝ}

omit [NeZero n] in
theorem mixed_error (x y : Point n)
    (h : ∀ {k : ℕ} (s : Fin k → Slot n), k ≤ 4 →
      |boostedVac B z s - boostedVac A z s| ≤ ε) :
    |chiralDifference B z x y - chiralDifference A z x y| ≤ 4*ε := by
  have a := abs_le.mp (h (doubleRows x y) le_rfl)
  have b := abs_le.mp (h (singleRows x) (by decide))
  have c := abs_le.mp (h (singleRows y) (by decide))
  have e := abs_le.mp (h (k:=0) Fin.elim0 (by decide))
  rw [chiralDifference,chiralDifference,abs_le]
  constructor <;> linarith only [a,b,c,e]

theorem weighted_error {F G : Config n → ℝ}
    (v : ∀ U, Magnetic.gaugeDensity β U ≠ 0 → |F U-G U| ≤ ε)
    (U : Config n) :
    |Magnetic.gaugeDensity β U * F U - XuGap.MagneticGrid.twistedGauge β U * G U| ≤
      Magnetic.gaugeDensity β U * ε := by
  rw [gauge_eq,←mul_sub,abs_mul,abs_of_nonneg (Recon.Flux.density_nonneg _ _)]
  by_cases t : Magnetic.gaugeDensity β U = 0
  · rw [t,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (v _ t) (Recon.Flux.density_nonneg _ _)

theorem integrated_error (p : 0 ≤ ε) (β z : ℝ) (d : ℕ)
    (a : ∀ U : Config n, Magnetic.gaugeDensity β U ≠ 0 →
      ∀ {k : ℕ} (s : Fin k → Slot n), k ≤ 4 →
        |boostedVac (truncated d U) z s - boostedVac (Magnetic.overlap U) z s| ≤ ε) :
    let t := (∫ U, Magnetic.gaugeDensity β U ∂linkMeasure n) * (4*ε)
    |cutIntegral n d β z - emptyIntegral n β z| ≤ t ∧
    ∀ x y : Point n,
      |mixedIntegral d β x y z - ∫ U, differenceDensity β z x y U ∂linkMeasure n| ≤ t := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have v : Integrable (boostedDensity β z Fin.elim0) (linkMeasure n) :=
    (boosted_cont _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨Radial.law_difference (cut_empty_finite _ _ _) v ?_,
    fun x y => Radial.law_difference (mixed_finite _ _ _ _ _) (difference_integrable _ _ _ _) ?_⟩
  · exact weighted_error (F:=fun U => boostedVac (truncated d U) z Fin.elim0)
      (G:=fun U => boostedVac (Magnetic.overlap U) z Fin.elim0)
      (fun U h => (a U h Fin.elim0 (by decide)).trans (by linarith))
  exact weighted_error (F:=fun U => chiralDifference (truncated d U) z x y)
    (G:=fun U => chiralDifference (Magnetic.overlap U) z x y)
    (fun U h => mixed_error x y (a U h))

end ExactContacts.Sampling
