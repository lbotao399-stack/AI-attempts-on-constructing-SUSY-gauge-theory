import TreeSlice.Physical

/-! Local value and derivative bounds through the prescribed order. The constant multiplies the directional bound inside its power. Every positive order retains one coupling factor. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

structure Jet (N : ℕ) (x : E) (t D A : ℝ) (f : E → Y) : Prop where
  pos : 1 ≤ A
  base : ‖f x‖ ≤ A
  motion : speed N x t (A*D) f

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

theorem Jet.nn (a : Jet N x t D A f) : 0 ≤ A := zero_le_one.trans a.pos

include ht hd in
theorem Jet.enlarge (a : Jet N x t D A f) (h : A ≤ B) : Jet N x t D B f := by
  refine ⟨a.pos.trans h,a.base.trans h,a.motion.1,fun i lo hi => ?_⟩
  exact (a.motion.2 i lo hi).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg a.nn hd) (mul_le_mul_of_nonneg_right h hd) i) ht)

include ht hd in
theorem Jet.pair (a : Jet N x t D A f) (b : Jet N x t D B g) :
    Jet N x t D (max A B) (fun y => (f y,g y)) := by
  refine ⟨a.pos.trans (le_max_left _ _),?_,FrozenLog.pair
    (a.enlarge ht hd (le_max_left _ B)).motion (b.enlarge ht hd (le_max_right A _)).motion⟩
  rw [Prod.norm_def]
  exact max_le_max a.base b.base

include ht hd in
theorem fixed {y : Y} (a : 1 ≤ A) (h : ‖y‖ ≤ A) :
    Jet N x t D A (fun _ => y) :=
  ⟨a,h,FrozenLog.static _ _ ht (mul_nonneg (zero_le_one.trans a) hd)⟩

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.Jet
#print axioms XuGap.LocalRows.Jet.nn
#print axioms XuGap.LocalRows.Jet.enlarge
#print axioms XuGap.LocalRows.Jet.pair
#print axioms XuGap.LocalRows.fixed
