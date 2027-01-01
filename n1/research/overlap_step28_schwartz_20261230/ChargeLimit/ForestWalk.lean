import ChargeLimit.ForestGauge

/-! The exact representative obtained by ordered parallel transport from each coarse anchor. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

def walk (U : Links (N*2) G) (x : Lattice N) (b : Bit) : G :=
  if hb : b = root then 1 else
    walk U x (lo b (top b hb)) * U (node x (lo b (top b hb)), top b hb)
termination_by (active b).card
decreasing_by exact smaller hb

lemma walk_root (U : Links (N*2) G) (x : Lattice N) : walk U x root = 1 := by
  rw [walk,dif_pos rfl]

lemma walk_step (U : Links (N*2) G) (x : Lattice N) (h : Branch b i) :
    walk U x (hi b i) = walk U x b * U (node x b,i) := by
  rw [walk,dif_neg (Branch.not_root b i),h.top_hi,lo_hi,Whitney.lo_eq h.low]

def lift (U : Links (N*2) G) (y : Paper.Lattice (N*2)) :=
  let p := (Whitney.cells N).symm y
  walk U p.1 p.2

lemma lift_node (U : Links (N*2) G) (x : Lattice N) (b : Bit) :
    lift U (node x b) = walk U x b := by
  rw [lift,← Whitney.cells_apply,Equiv.symm_apply_apply]

theorem anchor (U : Links (N*2) G) : Anchored (lift U) := by
  intro x
  rw [← Whitney.at_root,lift_node,walk_root]

lemma lift_step (U : Links (N*2) G) (x : Lattice N) (h : Branch b i) :
    lift U (node x b + unitStep i) = lift U (node x b) * U (node x b,i) := by
  rw [Whitney.step_lo x h.low,lift_node,lift_node,walk_step U x h]

def reduce (U : Links (N*2) G) := gauge (lift U) U

theorem fixed (U : Links (N*2) G) : Fixed (reduce U) := by
  intro x b i h
  simp only [reduce,gauge,lift_step U x h,mul_inv_cancel]

theorem preserve (U : Links (N*2) G) : coarse (reduce U) = coarse U :=
  (anchor U).keep U

end ChargeLimit.Forest
