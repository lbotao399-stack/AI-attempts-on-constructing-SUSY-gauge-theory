import DifferenceForm

/-!
# Two powers of the mesh on every ordered second difference
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {h : ℝ} {W : E →ₗ[ℂ] E} {u v : E}
variable {T : Directions E} {G : ℝ}

structure DifferenceBounds (T : Directions E) (W : E →ₗ[ℂ] E) (G h : ℝ) : Prop where
  pos : 0 ≤ G
  gradient : ∀ i z, ‖delta (T i) z‖ ≤ G*(‖W z‖ + h*‖z‖)
  comm : ∀ i, commutePrice W (T i) (G*h^2)

theorem quadratic_difference {x a : ℝ} (ha : 0 ≤ a) (g : x^2 ≤ 10*a^2 + a*x) : x ≤ 4*a := by
  by_contra! t
  linarith only [g,mul_pos (sub_pos.mpr t) (show 0<x+3*a by linarith),sq_nonneg a]

theorem regular_first (d : DifferenceBounds T W G h) (hh : 0 < h)
    (b : balancedAt h W u v) (low : ‖W u‖ ≤ h*‖u‖) (i : Fin 4) :
    ‖delta (T i) v‖ ≤ 2*G*h*‖u‖ := by
  have e := balanced_control hh b
  exact (d.gradient i v).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (e.2.1.trans low) (mul_le_mul_of_nonneg_left e.1 hh.le)) d.pos).trans_eq (by ring))

theorem regular_loss (d : DifferenceBounds T W G h) (hh : 0 < h)
    (b : balancedAt h W u v) (low : ‖W u‖ ≤ h*‖u‖) (i : Fin 4) :
    ‖delta (T i) (u-v)‖ ≤ 4*G*h*‖u‖ := by
  rw [delta_sub]
  have a := (d.gradient i u).trans (mul_le_mul_of_nonneg_left (add_le_add low le_rfl) d.pos)
  exact (norm_sub_le _ _).trans ((add_le_add a (regular_first d hh b low i)).trans_eq (by ring))

theorem regular_output (d : DifferenceBounds T W G h) (hh : 0 < h)
    (b : balancedAt h W u v) (low : ‖W u‖ ≤ h*‖u‖) (i : Fin 4) :
    ‖delta (T i) (W v)‖ ≤ 4*(G*h^2*‖u‖) := by
  obtain ⟨hv,hw,_⟩ := balanced_control hh b
  have g := d.pos
  have a := regular_first d hh b low i
  have t := regular_loss d hh b low i
  apply quadratic_difference (by positivity)
  refine (delta_form b (d.comm i)).trans ?_
  have x := mul_le_mul_of_nonneg_left (mul_le_mul a t (norm_nonneg _) (by positivity)) (sq_nonneg h)
  have y := mul_le_mul (mul_le_mul_of_nonneg_left a (show 0 ≤ G*h^2 by positivity))
    (hw.trans low) (norm_nonneg _) (by positivity)
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (show 0 ≤ G*h^2 by positivity))
    (norm_nonneg (delta (T i) (W v)))
  exact (add_le_add (add_le_add x y) z).trans_eq (by ring)

theorem regular_second (d : DifferenceBounds T W G h) (hh : 0 < h)
    (b : balancedAt h W u v) (low : ‖W u‖ ≤ h*‖u‖) (i j : Fin 4) :
    ‖delta (T i) (delta (T j) v)‖ ≤ (7*G^2*h^2)*‖u‖ := by
  have g := d.pos
  have a := comm_delta (d.comm j) v
  have e := (norm_le_norm_add_norm_sub (delta (T j) (W v)) (W (delta (T j) v))).trans
    (add_le_add (regular_output d hh b low j) (a.trans (mul_le_mul_of_nonneg_left
      (balanced_norm hh b) (by positivity))))
  exact (d.gradient i _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add e (mul_le_mul_of_nonneg_left (regular_first d hh b low j) hh.le)) g).trans_eq (by ring))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.quadratic_difference
#print axioms XuGap.MagneticGrid.regular_first
#print axioms XuGap.MagneticGrid.regular_loss
#print axioms XuGap.MagneticGrid.regular_output
#print axioms XuGap.MagneticGrid.regular_second
