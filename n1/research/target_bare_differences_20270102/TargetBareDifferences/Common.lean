import TargetBareDifferences.Lattice

/-! Specialize the existing one-array comparison, keeping the very same waves, fitted columns and centered reference. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction
open TargetProductBridge Filter
open TargetBareClover (reference ColumnsMap descends allowed extend extend_on
  restriction equivariant commutes extend_real)

open TargetBareClover (waves Wave mixtures calibrated tests)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Wave} {f : Fits}

theorem from_tests {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    {X : RawArray p N (waves Z)} {ι : Bare →ₗ[ℂ] X.R}
    (h : IsBare X (realize p N f) ι) (hf : valid f)
    (hc : IsCutoff c) (hp : ∀ i, 0 < p i) :
    (∃ a : OneArray c p N β e, a.Products ∧ a.Z = waves Z ∧
      a.mix = realize p N f ∧ a.ref = reference) ↔
    tests p N c β e (waves Z) (realize p N f) LinearMap.id X := by
  have eq := already_fitted p N hf
  have hh : IsBare X (mixtures (realize p N f)) ι := eq.symm ▸ h
  simpa only [eq, TargetBareClover.calibrate_id] using
    (TargetBareClover.physical (β := β) (e := e) hh hc hp LinearMap.id)

theorem first_data (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (Z : ℕ → ℕ → Wave) :
    ∃ (X : RawArray p N (waves Z)) (ι : Bare →ₗ[ℂ] X.R)
      (b : BareCentralDiff p N (realize p N native)),
      IsBare X (realize p N native) ι ∧ b.D = D ∧
      (∀ m n, allowed (realize p N native m n)) ∧
      (∀ m n, commutesStar (realize p N native m n)) ∧
      (∀ m n, (realize p N native m n).comp reference = reference) ∧
      (∀ m n x u, X.Φ m n (ι (reference u)) x = observe x (reference u)) := by
  obtain ⟨X,ι,h⟩ := instantiate p N Z native_valid
  exact ⟨X,ι,realizes p N native,h,rfl,actual_turns p N native_valid,
    actual_star p N native_valid native_real,actual_columns p N native_valid,
    read_column h native_valid⟩

end
end TargetBareDifferences

#print axioms TargetBareDifferences.from_tests
#print axioms TargetBareDifferences.first_data
