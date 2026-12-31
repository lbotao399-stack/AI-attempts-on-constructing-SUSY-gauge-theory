import ChargeLimit.EquationLimit
import ChargeLimit.CloverTransfer

/-! Use exactly the symmetric, clover-shifted breaking in the reflected test.
The two equation coefficients and both current coefficients may run. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily)
variable {L : Regulators} {M : Auxiliary L} {z y : ℂ} {s t : ℕ → ℂ}

def signal (L : Regulators) (hc : IsCutoff L.c) (M : Auxiliary L)
    (u v : ℕ → ℂ) (z y : ℂ) (α : Fin 4) (w : Window) (n : ℕ) : ℝ :=
  (∑ ν, ∑ d, star (mark z y ν α d) * ∑ a, conjugation d a *
    (series L hc M u v α (Fin.last 1) (first a)
      (packetTest (twoSlots (across w.plane (partialTest w.test ν)) w.test)) n /
        timeFactor a)).re

theorem signal_eq (hc : IsCutoff L.c) (hj : ∀ n, Admissible (M n))
    (u v : ℕ → ℂ) (z y : ℂ) (α : Fin 4) (w : Window) :
    signal L hc M u v z y α w = auxSignal L hc M z y α w := by
  have k (ν : Fin 4) (a : Paper.Field) :=
    series_eq hc hj u v α (Fin.last 1) (first a)
      (before (w.early.diff ν).across w.early).ordered2
  funext n
  simp only [signal,auxSignal,k]

def Small (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c) (s t u v : ℕ → ℂ)
    (z y : ℂ) :=
  ∀ (α : LatticeWard.Component) (i : Address B),
    Recurrent (signal L hc (Clover.family L s t) u v z y α.val (window B i))

theorem small_iff (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c)
    (s t u v : ℕ → ℂ) (z y : ℂ) :
    Small B L hc s t u v z y ↔ AuxSmall B L hc (Clover.family L s t) z y := by
  simp only [Small,AuxSmall,signal_eq hc (Clover.family_admissible L s t)]

theorem orders (h : Clover.Aligned L z y s t) (B : TestFamily) (hb : BoundedLimit L)
    (u v : ℕ → ℂ) {A : ℕ → Coefficients} (ha : Approaches A (euclideanRows z y)) :
    Small B L hb.converges.cutoff s t u v z y ↔ Restored L hb.converges.cutoff A :=
  (small_iff _ _ _ _ _ _ _ _ _).trans (Clover.orders h B hb ha)

theorem transfer (h : Clover.Aligned L z y s t) (B : TestFamily) (hb : BoundedLimit L)
    (u v : ℕ → ℂ) :
    Small B L hb.converges.cutoff s t u v z y ↔ Quiet B L z y :=
  (small_iff _ _ _ _ _ _ _ _ _).trans (Clover.transfer h B hb)

end ChargeLimit.Equation
