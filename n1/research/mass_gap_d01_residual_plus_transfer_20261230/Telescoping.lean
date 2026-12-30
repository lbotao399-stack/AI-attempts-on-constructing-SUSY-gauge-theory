import MassLift.Increment
import MassLift.Translate

/-! An explicit comparison of two physical words on the same lattice. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

def amount (r : ℕ) (w : Word) : ℝ := (w.map fun p => gauge r p.2).prod

theorem amount_cons (p : Mark) (w : Word) (r : ℕ) :
    amount r (p :: w) = gauge r p.2 * amount r w := rfl

theorem amount_nonneg (r : ℕ) (w : Word) : 0 ≤ amount r w :=
  weights_nonneg _ _ fun _ _ => apply_nonneg _ _

theorem amount_shift (r : ℕ) (v : E4) (w : Word) :
    amount r (w.map (shiftM v)) ≤ amount (r+1) w := by
  unfold amount
  rw [List.map_map]
  exact weights_mono _ _ w (fun _ _ => apply_nonneg _ _) fun _ _ => stays _ _ _

theorem telescoping {F : Word → ℂ} (h : Increment F) {w : Word} {d B : ℝ}
    {v : E4} (hv : ‖v‖ ≤ d) (hB : 0 ≤ B) {r : ℕ}
    (hb : ∀ u, List.Forall₂ (nearby d) w u → ‖F u‖ ≤ B * amount r u) :
    ‖F (w.map (shiftM v)) - F w‖ ≤ B * w.length * amount (r+1) w * ‖v‖ := by
  have hd := (norm_nonneg _).trans hv
  induction w generalizing F B with
  | nil => simp
  | cons p w ih =>
    have zero : 0 ≤ gauge (r+1) p.2 := apply_nonneg _ _
    have one := hb (stepMark v p :: w.map (shiftM v)) (.cons (nearby_step hv p) (shift_all hv w))
    rw [amount_cons] at one
    have c := change_test r p.2 v
    have big : ‖F (stepMark v p :: w.map (shiftM v))‖ ≤
        B * (gauge (r+1) p.2 * ‖v‖ * amount (r+1) w) :=
      one.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul c (amount_shift r v w) (amount_nonneg _ _) (by positivity)) hB)
    have tail (u : Word) (hu : List.Forall₂ (nearby d) w u) :
        ‖F (p :: u)‖ ≤ (B * gauge (r+1) p.2) * amount r u := by
      apply le_trans (hb _ (.cons (nearby_self hd p) hu))
      rw [amount_cons, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (gauge_mono (Nat.le_succ _) _) (amount_nonneg _ _)) hB
    have step : F (shiftM v p :: w.map (shiftM v)) =
        F (stepMark v p :: w.map (shiftM v)) + F (p :: w.map (shiftM v)) :=
      h [] v p _
    rw [List.map_cons,step,add_sub_assoc]
    refine (norm_add_le _ _).trans ((add_le_add big
      (ih (increment_rest h p) (mul_nonneg hB zero) tail)).trans ?_)
    rw [amount_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

#print axioms MassLift.amount
#print axioms MassLift.amount_cons
#print axioms MassLift.amount_nonneg
#print axioms MassLift.amount_shift
#print axioms MassLift.telescoping

end MassLift
end
