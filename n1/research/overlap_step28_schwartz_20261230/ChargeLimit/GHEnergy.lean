import ChargeLimit.GHUniform
import ChargeLimit.GHSymbol

/-! The constant-link energy is the exact sum of translated free relative logarithms for all real amplitudes. -/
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

lemma log_blocks [Fintype M] [Fintype A] [DecidableEq A] (X Y : M → Mat A A)
    (hx : ∀ k, (X k).det ≠ 0) (hy : ∀ k, (Y k).det ≠ 0) :
    Real.log ‖(diag X).det / (diag Y).det‖ =
      ∑ k, (Real.log ‖(X k).det‖ - Real.log ‖(Y k).det‖) := by
  have hn : ∀ k, ‖(X k).det‖ ≠ 0 := fun k => norm_ne_zero_iff.mpr (hx k)
  have hm : ∀ k, ‖(Y k).det‖ ≠ 0 := fun k => norm_ne_zero_iff.mpr (hy k)
  rw [diag_det,diag_det,norm_div,norm_prod,norm_prod,
    Real.log_div (Finset.prod_ne_zero_iff.mpr (fun k _ => hn k))
      (Finset.prod_ne_zero_iff.mpr (fun k _ => hm k)),
    Real.log_prod (fun k _ => hn k),Real.log_prod (fun k _ => hm k),Finset.sum_sub_distrib]

lemma shift_zero (c : Root) (i : Fin 4) (u : Space) : shift c i 0 u = u := by simp [shift]

theorem energy_sum (N : ℕ+) (i : Fin 4) (hh : h ≠ 0) (t : ℝ) :
    energy (1 : Sites N) i h t =
      ∑ k : Lattice N, profile i 1 h (momentum k) t := by
  simp only [energy,profile,vector_diag N i _ hh,ghost_diag,label,shift_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hv (u : Space) := (free_ne c i (r:=1) (u:=u) (Or.inl hh)).1
  have hg (u : Space) := (free_ne c i (r:=1) (u:=u) (Or.inl hh)).2
  rw [log_blocks _ _ (fun _ => hv _) (fun _ => hv _),
    log_blocks _ _ (fun _ => hg _) (fun _ => hg _),Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold price
  ring

end ChargeLimit.VectorLoop.Holonomy
