import ChargeLimit.PushReadings

/-! An explicit target for a marked estimate on the coarse action. Take the
Step 25 combination x - q y, with x = -4 E_H and y = E_L/2 for the literal response. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

open Ordered LatticeWard Intrinsic
open Physical (TestFamily)
open Mixing (Runs ratio fitted fitted_ok Together Valid Factors RelativeSmall)
variable {L : Regulators} {B : TestFamily} {b : Runs} {Z : ℕ → Cube.Normalizer}

def linkFactor (Z : ℕ → Cube.Normalizer) (b : Runs) : Factors :=
  fun α n => Mixing.scale Z b α n * (b (Cube.side α) n).q / (-2)

def spinFactor (Z : ℕ → Cube.Normalizer) (b : Runs) : Factors :=
  fun α n => -4 * Mixing.scale Z b α n

def value (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c)
    (Z : ℕ → Cube.Normalizer) (b : Runs) (p : Slot B) (n : ℕ) :=
  series L hc (fitted L Z b) (linkFactor Z b p.1.val) (spinFactor Z b p.1.val)
    p.1.val (Fin.last 1) (LatticeWard.first p.label) p.pair n

def Estimate (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c)
    (Z : ℕ → Cube.Normalizer) (b : Runs) :=
  ∀ p : Slot B, Tendsto (fun n =>
    value B L hc Z b p n / (Mixing.size (ratio Z b p.1.val n) : ℂ)) atTop (𝓝 0)

theorem estimate_iff (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c)
    (Z : ℕ → Cube.Normalizer) (b : Runs) :
    Estimate B L hc Z b ↔ RelativeSmall B L hc (ratio Z b) (fitted L Z b) := by
  rw [← Equation.test_iff B L hc Z b (linkFactor Z b) (spinFactor Z b)]
  simp only [Estimate,value,series_eq hc (fitted_ok L Z b),Equation.Test]

theorem orders {t : ℕ → ℂ} {A : ℕ → Coefficients}
    (h : Cube.Calibration L Z) (hb : BoundedLimit L) (ha : Valid b)
    (ht : Together (ratio Z b) t) (hs : Active B L.table)
    (hA : Approaches A (euclideanRows 1 (Intrinsic.slope B L.table))) :
    Estimate B L hb.converges.cutoff Z b ↔
      Tendsto t atTop (𝓝 (Intrinsic.slope B L.table)) ∧ Restored L hb.converges.cutoff A :=
  (estimate_iff _ _ _ _ _).trans (Mixing.orders h hb ha ht hs hA)

theorem minors {t : ℕ → ℂ} (h : Cube.Calibration L Z) (hb : BoundedLimit L) (ha : Valid b)
    (ht : Together (ratio Z b) t) (he : Estimate B L hb.converges.cutoff Z b) :
    Mixing.Checks B L hb.converges.cutoff Z :=
  Mixing.fitted_minors h hb ha ht ((estimate_iff _ _ _ _ _).mp he)

end ChargeLimit.Push
