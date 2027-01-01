import ChargeLimit.SusceptibilityEven
import ChargeLimit.ShellOrders

/-! One scalar massless lattice measurement suffices for the growth
part of the calibrated two-point comparison. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

open ScalarMass (mean)
open Finite (IndexWindow)
variable {κ : SU2 → ℝ} {β : ℝ}

open Filter Ordered
open scoped Topology
open Separated (Slow Moments)
variable {P : Regulators} {k n : ℕ}

open Intrinsic LatticeWard
open Physical (TestFamily)
open Mixing (Runs ratio Together Valid)
open Separated (Scales Probes)
variable {B : TestFamily} {b : Runs} {G : ℕ → Cube.Normalizer}

theorem compare (h : P.Scaling) (hw : Window P) (ha : Valid b) (hm : Bound P 2)
    (hl : Probes B P) (hc : Scales P G) (e : Slot B → Option Bool) :
    Separated.Test P h.cutoff G b e ↔ Push.Estimate B P h.cutoff G b :=
  Separated.test_iff h ha ((two_point h hw).mpr hm) hl hc (Separated.window hw e)

theorem orders {t : ℕ → ℂ} {A : ℕ → Coefficients}
    (h : Cube.Calibration P G) (hb : BoundedLimit P) (ha : Valid b)
    (ht : Together (ratio G b) t) (hs : Active B P.table)
    (hA : Approaches A (euclideanRows 1 (Intrinsic.slope B P.table)))
    (hw : Window P) (hm : Bound P 2) (hl : Probes B P) (hc : Scales P G)
    (e : Slot B → Option Bool) :
    Separated.Test P hb.converges.cutoff G b e ↔
      Tendsto t atTop (𝓝 (Intrinsic.slope B P.table)) ∧ Restored P hb.converges.cutoff A :=
  (compare hb.converges.scaling hw ha hm hl hc e).trans (Push.orders h hb ha ht hs hA)

end ChargeLimit.Susceptibility
