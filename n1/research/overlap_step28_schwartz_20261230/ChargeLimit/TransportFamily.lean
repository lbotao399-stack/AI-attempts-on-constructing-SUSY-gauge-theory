import ChargeLimit.TransportSection

/-! Backward induction constructs the exact invariant family of sections on every level of this return. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

namespace Estimates

theorem sections (e : Estimates T p N) (hs : s ≤ N) :
    Section T p s (T.lift N s) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    rw [T.lift_top]
    exact (e.frame N le_rfl).section
  | of_succ s hs ih =>
    rw [T.lift_step hs]
    exact (e.step s hs).section (e.frame s (by omega)) (e.frame (s+1) hs) ih

theorem matrix (e : Estimates T p N) (hs : s < N) :
    Near (p.cost s) (p.L s) (p.H s) (T.M N s) :=
  (e.step s hs).near (e.frame s hs.le) (e.frame (s+1) hs) (e.sections hs)

theorem transport (e : Estimates T p N) (hs : s < N) (x : Read) :
    T.step s (T.lift N (s+1) x) = T.lift N s (T.M N s x) := by
  rw [T.lift_step hs]
  exact (e.step s hs).intertwine (e.frame s hs.le) (e.frame (s+1) hs) (e.sections hs) x

lemma undo (e : Estimates T p N) (hs : s < N) (x : Read) :
    back (T.M N s) (T.M N s x) = x :=
  (e.matrix hs).undo (e.step s hs).ratio x

lemma redo (e : Estimates T p N) (hs : s < N) (x : Read) :
    T.M N s (back (T.M N s) x) = x :=
  (e.matrix hs).redo (e.step s hs).ratio x

end Estimates

end ChargeLimit.Transport
