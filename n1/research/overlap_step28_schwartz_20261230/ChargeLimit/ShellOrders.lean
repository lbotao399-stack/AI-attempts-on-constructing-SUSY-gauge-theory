import ChargeLimit.ShellFitted

/-! With the scalar and coefficient estimates, the two-point test on
the internal centered breaking is equivalent to the all-orders target. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

open Intrinsic LatticeWard
open Physical (TestFamily)
open Mixing (Runs ratio fitted fitted_ok Together Valid Factors RelativeSmall)
variable {P : Regulators} {B : TestFamily} {b : Runs} {G : ℕ → Cube.Normalizer}

variable {e : Slot B → Option Bool}

theorem permit (B : TestFamily) (P : Regulators) : Permit (B:=B) P (fun _ => none) :=
  fun _ => ordinary P

theorem window (hw : ∀ᶠ n in atTop, Finite.IndexWindow (P.N n) P.c)
    (e : Slot B → Option Bool) : Permit P e := by
  intro p
  cases e p with
  | none => exact ordinary P
  | some b => exact projected hw b

theorem orders {t : ℕ → ℂ} {A : ℕ → Coefficients}
    (h : Cube.Calibration P G) (hb : BoundedLimit P) (ha : Valid b)
    (ht : Together (ratio G b) t) (hs : Active B P.table)
    (hA : Approaches A (euclideanRows 1 (Intrinsic.slope B P.table)))
    (hm : Moments P 1) (hl : Probes B P) (hc : Scales P G) (hp : Permit P e) :
    Test P hb.converges.cutoff G b e ↔
      Tendsto t atTop (𝓝 (Intrinsic.slope B P.table)) ∧ Restored P hb.converges.cutoff A :=
  (test_iff hb.converges.scaling ha hm hl hc hp).trans (Push.orders h hb ha ht hs hA)

end ChargeLimit.Separated
