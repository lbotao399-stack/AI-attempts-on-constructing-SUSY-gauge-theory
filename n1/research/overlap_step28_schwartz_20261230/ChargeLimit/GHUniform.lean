import ChargeLimit.GHDiagonal

/-! Diagonalize the ghost, its inverse and the fully completed Wilson vector matrix at every constant background. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open Complex (I)
open RealWave (R W G Q link corners energy)
variable {p q : Fin 4} {x y : ℂ}
open Screening (Sites)
open FiniteDet (coeff)
variable {M A B D : Type} [DecidableEq M]

lemma diag_unit [DecidableEq A] (x : ℂ) :
    x • (1:Mat (M × A) (M × A)) = diag (fun _ : M => x • (1:Mat A A)) := by
  rw [← diag_one,diag_scale]

lemma ghost_diag (N : ℕ+) (i : Fin 4) (c : Root) (h t : ℝ) :
    G (1 : Sites N) i c h t =
      diag (fun k : Lattice N => (ghost (charge c) i).base 1 h (label c i t k)) := by
  rw [G,gradient_diag N i c h t,diag_adj,diag_mul,diag_unit,diag_add]
  rfl

lemma inv_diag (N : ℕ+) (i : Fin 4) (c : Root) (hh : h ≠ 0) (t : ℝ) :
    (G (1 : Sites N) i c h t)⁻¹ =
      diag (fun k : Lattice N => scalarInv 1 h (label c i t k)) := by
  apply Matrix.inv_eq_right_inv
  rw [ghost_diag,diag_mul]
  simp only [scalar_inverse _ _ (Or.inl hh),diag_one]

theorem vector_diag (N : ℕ+) (i : Fin 4) (c : Root) (hh : h ≠ 0) (t : ℝ) :
    Q (1 : Sites N) i c h t =
      diag (fun k : Lattice N => (vector (charge c) i).base 1 h (label c i t k)) := by
  let T := regulator (charge c) i
  let X := fun k : Lattice N => T.base 1 h (label c i t k)
  have he : 1 + diag X = diag (fun k => 1 + X k) := by rw [← diag_one,diag_add]
  have ht : (h:ℂ)^2 • (G (1 : Sites N) i c h t)⁻¹ = diag X := by
    rw [inv_diag N i c hh t,diag_scale]
    rfl
  simp only [Q,ht,he,gradient_diag N i c h t,wilson_diag N i c h t,diag_adj,diag_mul,
    diag_add,diag_copies,diag_scale]
  rfl

end ChargeLimit.VectorLoop.Holonomy
