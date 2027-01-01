import ChargeLimit.TurnPlace

/-! Uniform Hilbert-Schmidt and trace costs for a sparse color hopping matrix. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

open Relative (Bound)
open Propagator (green)
variable {N : ℕ+} {cut : Lattice N} {k : Fin 4} {A : Tree.Links N}
variable {u : Lattice N → ℝ} {L : Lattice N → Color} {s : ℝ}

structure Small (L : Lattice N → Color) (u : Lattice N → ℝ) : Prop where
  bound : ∀ x i j, ‖L x i j‖ ≤ u x
  diagonal : ∀ x i, ‖L x i i‖ ≤ 2 * u x ^ 2

lemma Small.load (h : Small L u) (f : Lattice N → Lattice N) :
    Schatten.load (place f L) ≤ 108 * ∑ x, u x ^ 2 := by
  have ht : ∀ p : Component N, ∑ q, ‖place f L p q‖ ≤ 3 * u p.1 := by
    intro p
    rw [rows]
    simpa using (Finset.sum_le_sum (s:=Finset.univ)
      (fun j _ => h.bound p.1 p.2.2 j))
  refine le_trans (b:=∑ p : Component N, 9 * u p.1 ^ 2) ?_ ?_
  · apply Finset.sum_le_sum
    intro p _
    exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (ht p) 2).trans_eq
      (by ring)
  rw [repeat_spin (N:=N) (fun x => 9 * u x ^ 2),← Finset.mul_sum]
  exact le_of_eq (by ring)

lemma Small.color (h : Small L u) (f : Lattice N → Lattice N) :
    Propagator.colorLoad (place f L) ≤ 24 * ∑ x, u x ^ 2 := by
  refine le_trans (b:=∑ p : Component N, 2 * u p.1 ^ 2) ?_ ?_
  · apply Finset.sum_le_sum
    intro p _
    rw [same_color]
    exact h.diagonal _ _
  rw [repeat_spin (N:=N) (fun x => 2 * u x ^ 2),← Finset.mul_sum]
  exact le_of_eq (by ring)

lemma size_load (E : FieldOp N) : Schatten.hs E ^ 2 ≤ Schatten.load E := by
  have hb : ∀ q, ‖Schatten.line (1:FieldOp N) q‖ ≤ 1 := by
    intro q
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [Schatten.line_square]
    simp [Matrix.one_apply,apply_ite norm,ite_pow]
  simpa using Schatten.weighted E hb

theorem Small.price (h : Small L u) (f : Lattice N → Lattice N) (cut : Lattice N)
    (hs : ∑ x, u x ^ 2 ≤ s^2) (hp : 0 ≤ s) (hl : s ≤ 1) :
    Bound cut (place f L) (600*s) := by
  have hg := (h.load f).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [size_load (place f L),hg,sq_nonneg s]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [Propagator.weighted_square (place f L) cut,hg,sq_nonneg s]
  intro X Y hx hy
  refine (Propagator.color_trace _ hx hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith only [h.color f,hs,mul_le_of_le_one_left hp hl,hp]

end ChargeLimit.ComplexLink
