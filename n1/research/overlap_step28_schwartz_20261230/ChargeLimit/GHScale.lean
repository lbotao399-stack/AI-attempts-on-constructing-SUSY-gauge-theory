import ChargeLimit.GHProfile

/-! The arbitrary massive dilation of a translated relative logarithm cancels the scalar determinants from the change of units. -/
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
open MeshLimit (sample strip strip_compact strip_safe)
variable {x y : Space} {C δ m₀ : ℝ} {p : Base}

lemma shift_scale (c : Root) (i : Fin 4) (t s : ℝ) (u : Space) :
    shift c i (t*s) (t • u) = t • shift c i s u := by
  rw [shift,shift,smul_add,smul_smul,mul_left_comm]

lemma shift_law (e : Change) (hh : e.h ≠ 0) (c : Root) (i : Fin 4) (u v : Space) :
    price c i e.R e.H (e.t • u) - price c i e.R e.H (e.t • v) =
      price c i e.r e.h u - price c i e.r e.h v := by
  have he (x : Space) := free_ne c i (r:=e.r) (u:=x) (Or.inl hh)
  have hv (x : Space) := norm_ne_zero_iff.mpr (he x).1
  have hg (x : Space) := norm_ne_zero_iff.mpr (he x).2
  have hn (n : ℕ) : ‖(e.c^2)^n‖ ≠ 0 := norm_ne_zero_iff.mpr (pow_ne_zero _ (pow_ne_zero _ e.cn))
  simp only [price,(e.vector_law (charge c) i).base,(e.ghost_law (charge c) i).base,Matrix.det_smul,norm_mul,
    Real.log_mul (hn _) (hv _),Real.log_mul (hn _) (hg _)]
  ring

lemma profile_scale (e : Change) (hh : e.h ≠ 0) (i : Fin 4) (u : Space) (s : ℝ) :
    profile i e.R e.H (e.t • u) (e.t*s) = profile i e.r e.h u s := by
  unfold profile
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [shift_scale,shift_law e hh]

end ChargeLimit.VectorLoop.Holonomy
