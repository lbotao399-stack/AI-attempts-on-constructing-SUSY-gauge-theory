import ChargeLimit.EquationSignal
import ChargeLimit.MixingOrders

/-! The actual separated auxiliary breaking for the fitted Step 25 current.
Allow arbitrary chiral sequences for both equation coefficients. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open Filter Ordered Physical LatticeWard Intrinsic
open Mixing (Runs ratio fitted fitted_ok Together Valid Factors RelativeSmall)
variable {L : Regulators} {B : TestFamily} {a : Runs} {G : ℕ → Cube.Normalizer}

def Test (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c) (G : ℕ → Cube.Normalizer)
    (a : Runs) (u v : Factors) :=
  ∀ p : Slot B, Tendsto (fun n =>
    series L hc (fitted L G a) (u p.1.val) (v p.1.val) p.1.val (Fin.last 1)
      (LatticeWard.first p.label) p.pair n / (Mixing.size (ratio G a p.1.val n) : ℂ))
    atTop (𝓝 0)

lemma test_iff (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c)
    (G : ℕ → Cube.Normalizer) (a : Runs) (u v : Factors) :
    Test B L hc G a u v ↔ RelativeSmall B L hc (ratio G a) (fitted L G a) := by
  unfold Test RelativeSmall
  refine forall_congr' fun p => ?_
  simp only [series_eq hc (fitted_ok L G a) _ _ _ _ _ p.ordered,Mixing.probe]

theorem fitted_orders {r : ℕ → ℂ} {A : ℕ → Coefficients}
    (h : Cube.Calibration L G) (hb : BoundedLimit L) (ha : Valid a)
    (ht : Together (ratio G a) r) (hs : Active B L.table)
    (hA : Approaches A (euclideanRows 1 (Intrinsic.slope B L.table))) (u v : Factors) :
    Test B L hb.converges.cutoff G a u v ↔
      Tendsto r atTop (𝓝 (Intrinsic.slope B L.table)) ∧ Restored L hb.converges.cutoff A :=
  (test_iff _ _ _ _ _ _ _).trans (Mixing.orders h hb ha ht hs hA)

end ChargeLimit.Equation
