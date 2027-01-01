import TargetScheduleSuffix.Collar

/-! The actual bare coefficient is the last fitted level less twice the startup constant. Only the real interval is needed for the three schedule estimates. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open TargetReconstruction.Energy
attribute [local instance] History.ng History.space History.conj

structure Registered (P : Schedules) where
  run : ∀ (_ _ n : ℕ), History n
  κ : ℝ
  base : ∀ l i N, P.hi ≤ (run l i N).r 0 / 8
  io : ∀ l i N, ∀ t ∈ Icc P.lo P.hi,
    (P.b l i N t).re = (terminal (run l i N) t).re - 2 * κ

variable {P : Schedules} (H : Registered P) (lo : 0 ≤ P.lo)

include lo H

theorem read_domain {t : ℝ} (ht : t ∈ Icc P.lo P.hi) (l i N : ℕ) :
    domain (H.run l i N) t :=
  real_domain _ lo (H.base l i N) ht

theorem actual_rate (l i N : ℕ) (x : ℝ) (hx : x ∈ Icc P.lo P.hi)
    (y : ℝ) (hy : y ∈ Icc P.lo P.hi) (le : x ≤ y) :
    398 / 399 * (y - x) ≤ (P.b l i N y).re - (P.b l i N x).re ∧
    (P.b l i N y).re - (P.b l i N x).re ≤ 400 / 399 * (y - x) := by
  rw [H.io l i N _ hy,H.io l i N _ hx,sub_sub_sub_cancel_right]
  exact secant _ (read_domain H lo hx l i N) (read_domain H lo hy l i N) le (Fin.last N)

theorem rate :
    ∃ c > 0, ∃ D : ℝ, ∀ l i N, ∀ x ∈ Icc P.lo P.hi, ∀ y ∈ Icc P.lo P.hi, x ≤ y →
      c * (y - x) ≤ (P.b l i N y).re - (P.b l i N x).re ∧
      (P.b l i N y).re - (P.b l i N x).re ≤ D * (y - x) :=
  ⟨398/399,by norm_num,400/399,actual_rate H lo⟩

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.Registered
#print axioms TargetScheduleSuffix.read_domain
#print axioms TargetScheduleSuffix.actual_rate
#print axioms TargetScheduleSuffix.rate
