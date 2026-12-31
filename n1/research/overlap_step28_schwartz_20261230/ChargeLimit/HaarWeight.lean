import ChargeLimit.HaarDisintegrate

/-! All dependence on the discarded links resides in a single
nonnegative scalar marginal of the Wilson weight. The vacuum density
retains the normalized gluino integral at the exposed coarse links. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

open Contact

def actionWeight (β : ℝ) (c : SU2 → ℝ) : Retained N → ℝ :=
  marginal (wilsonWeight β c)

def vacuum (β : ℝ) (c : SU2 → ℝ) : Retained N → ℝ :=
  marginal (density β c)

variable {c : SU2 → ℝ}

lemma links_rebuild (U : GaugeField (N*2)) (X : Retained N) :
    fermionLinks (rebuild U X) = X.1 := congrArg Prod.fst (retain_rebuild U X)

lemma squares_rebuild (U : GaugeField (N*2)) (X : Retained N) :
    squares (rebuild U X) = X.2 := congrArg Prod.snd (retain_rebuild U X)

theorem vacuum_eq_weight (β : ℝ) (c : SU2 → ℝ) (X : Retained N) :
    vacuum β c X = actionWeight β c X * (gluinoIntegral (Paper.opposite N) X.1 0 0).re := by
  simp only [vacuum,actionWeight,marginal,density,links_rebuild,integral_mul_const]

lemma action_cont (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Continuous (actionWeight (N:=N) β c) :=
  marginal_continuous (wilsonFamily N β hc).continuous

lemma action_nonneg (β : ℝ) (hc : IsCutoff c) (X : Retained N) :
    0 ≤ actionWeight β c X := marginal_nonneg (wilsonFamily N β hc).nonneg X

lemma action_free (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    0 < actionWeight β c (1 : Retained N) :=
  marginal_positive (wilsonFamily N β hc).continuous
    (wilsonFamily N β hc).nonneg (wilsonFamily N β hc).free

lemma vacuum_cont (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Continuous (vacuum (N:=N) β c) := marginal_continuous (density_continuous N β hc)

lemma vacuum_nonneg (β : ℝ) (hc : IsCutoff c) (X : Retained N) :
    0 ≤ vacuum β c X := marginal_nonneg (density_nonneg hc) X

lemma vacuum_free (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    0 < vacuum β c (1 : Retained N) :=
  marginal_positive (density_continuous N β hc) (density_nonneg hc) (density_free N β hc)

end ChargeLimit.Haar
