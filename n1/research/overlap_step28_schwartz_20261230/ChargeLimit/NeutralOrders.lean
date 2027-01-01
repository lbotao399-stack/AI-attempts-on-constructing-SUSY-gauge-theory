import ChargeLimit.NeutralInputs

/-! Transfer the actual projected or unprojected internal breaking
to the all-orders assertion with the zero-index comparison. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Neutral
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}
open Separated (ward Slow smear radius SpaceGap series)
open Susceptibility (Window)

open Intrinsic LatticeWard
open Physical (TestFamily)
open Mixing (Runs ratio fitted fitted_ok Together Valid Factors RelativeSmall)
variable {P : Regulators} {B : TestFamily} {b : Runs} {G : ℕ → Cube.Normalizer}

open Separated (Probes Scales)

theorem compare (h : P.Scaling) (hw : Window P) (ha : Valid b) (hj : Joint B P G b)
    (e : Slot B → Option Bool) :
    Separated.Test P h.cutoff G b e ↔ Push.Estimate B P h.cutoff G b := by
  rw [Push.estimate_iff,← Equation.test_iff B P h.cutoff G b (Push.linkFactor G b)
    (Push.spinFactor G b)]
  unfold Separated.Test Equation.Test
  refine forall_congr' fun p => ?_
  obtain ⟨hu,hv⟩ := factors h ha p.1.val (hj p)
  exact relative h hw (fitted_ok P G b) (Separated.fitted_local P G b) (by trivial)
    hu hv (e p) p.1.val (Fin.last 1) p.ordered

theorem orders {t : ℕ → ℂ} {A : ℕ → Coefficients}
    (h : Cube.Calibration P G) (hb : BoundedLimit P) (ha : Valid b)
    (ht : Together (ratio G b) t) (hs : Active B P.table)
    (hA : Approaches A (euclideanRows 1 (Intrinsic.slope B P.table)))
    (hw : Window P) (hj : Joint B P G b) (e : Slot B → Option Bool) :
    Separated.Test P hb.converges.cutoff G b e ↔
      Tendsto t atTop (𝓝 (Intrinsic.slope B P.table)) ∧ Restored P hb.converges.cutoff A :=
  (compare hb.converges.scaling hw ha hj e).trans (Push.orders h hb ha ht hs hA)

end ChargeLimit.Neutral
