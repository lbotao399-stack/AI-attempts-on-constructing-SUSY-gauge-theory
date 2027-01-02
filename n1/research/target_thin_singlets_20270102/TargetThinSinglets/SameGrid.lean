import TargetThinSinglets.Measured

/-! A finite triangular equivalence on the actual array, including all contacts. Each upper bound tests just one real part at each order. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
theorem moment_of_sample (hc : IsCutoff c) (hp : 0 < p m)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (j : ℕ) (h : ∀ i ≤ j, upper (fun n => (K m n : ℝ)) (sample X c β' hp r i)) :
    scalar c K β' m j :=
  scalar_of_moments hc hk j fun i hi => moment_upper hc hp hk hz hr i (h i hi)

theorem finite_test (X : RawArray p K F) (hc : IsCutoff c) (hp : 0 < p m)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (j : ℕ) :
    (∀ i ≤ j, scalar c K β' m i) ↔
      ∀ i ≤ j, upper (fun n => (K m n : ℝ)) (sample X c β' hp r i) := by
  constructor
  · intro h i hi
    exact upper_of (sample_slow X hc hp hk hz hr i fun l hl => h l (hl.trans hi))
  · intro h i hi
    exact moment_of_sample (X := X) hc hp hk hz hr i fun l hl => h l (hl.trans hi)

theorem sample_iff (X : RawArray p K F) (hc : IsCutoff c) (hp : 0 < p m)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n)) :
    (∀ q, centerAt c K β' m q) ↔
      ∀ i, upper (fun n => (K m n : ℝ)) (sample X c β' hp r i) := by
  rw [centered_iff hc hk]
  exact ⟨fun h i => (finite_test X hc hp hk hz hr i).mp (fun j _ => h j) i le_rfl,
    fun h i => (finite_test X hc hp hk hz hr i).mpr (fun j _ => h j) i le_rfl⟩

end
end TargetThinSinglets

#print axioms TargetThinSinglets.moment_of_sample
#print axioms TargetThinSinglets.finite_test
#print axioms TargetThinSinglets.sample_iff
