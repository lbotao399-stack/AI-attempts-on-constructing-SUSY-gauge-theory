import GoT.Lib.Move

/-!
# The charges on bands of bounded energy

The charges commute with translations on local vectors by `variation` and `field_trans`, and on all
smooth vectors by `cyclic` and `charge_star`. The bound is the diagonal of `charge_mixed`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT.ChargeBound

open Move

variable {T : Theory}

theorem charge_move (h : Core T) (α x) (v : T.U.smooth) :
    T.Q α (T.U.move x v) = T.U.move x (T.Q α v) :=
  comm_smooth h _ _ (star_charge h α) x
    (comm_local h _ _ (h.charge_vacuum α).1 (fun V g => (h.variation α V g).1) x) v

theorem chargeb_move (h : Core T) (α x) (v : T.U.smooth) :
    T.Qb α (T.U.move x v) = T.U.move x (T.Qb α v) :=
  comm_smooth h _ _ (h.charge_star α) x
    (comm_local h _ _ (h.charge_vacuum α).2 (fun V g => (h.variation α V g).2) x) v

end GoT.ChargeBound
