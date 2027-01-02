import TargetThinNull.Test

/-! Taking the standalone reading for the scalar leaves exactly one connected error. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

theorem times_vacuum (hc : IsCutoff c) (X : RawArray p N Z)
    (β : ℕ → ℕ → ℝ) (m n : ℕ) (D : SumOf X.R) :
    integral X c β m n D = applySum (X.value c β m n) D * vacuum (N m n) (β m n) c := by
  exact (div_eq_iff (vacuum_ne _ _ hc)).mp (one_Z X c β m n D)

theorem canonical (hc : IsCutoff c) {D : SumOf X.R} {q : Word X.R}
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ‖connected (X.value c β m n) D q‖ ≤ ε) :
    scalarTest X c β m n D q (applySum (X.value c β m n) D) ε := by
  unfold scalarTest
  dsimp only
  rw [times_vacuum hc,times_vacuum hc,times_vacuum hc]
  constructor
  · rw [show applySum (X.value c β m n) [(1,q)] = X.value c β m n q by simp [applySum],
      ← mul_assoc,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · rw [sub_self,norm_zero]
    exact mul_nonneg he (norm_nonneg _)

end
end TargetThinNull

#print axioms TargetThinNull.times_vacuum
#print axioms TargetThinNull.canonical
