import ChargeLimit.Bulk.Mass
import ChargeLimit.HaarUniform
import ChargeLimit.AsymDilation

/-! A continuous cutoff bounds the mass of a product cap from below in the original probability normalization. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put cosines)
open Asymptotic (dim)
variable {E : Type} [Fintype E] {N : ℕ+} {t a d b r s J K H : ℝ}
  {f : Links E → ℝ} {u : Space E} {g : Space E → ℝ} {x : Links E} {W : LocalHaar.Window}

def bump (d : ℝ) (x : Links E) := max 0 (min 1 (2 - 2*dist x 1/d))

lemma bump_cont (E : Type) [Fintype E] (d : ℝ) : Continuous (bump (E:=E) d) := by
  unfold bump
  fun_prop

lemma bump_nn (x : Links E) (d : ℝ) : 0 ≤ bump d x := le_max_left _ _

lemma bump_le (x : Links E) (d : ℝ) : bump d x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma full (hd : 0 < d) (hx : dist x 1 ≤ d/2) : bump d x = 1 := by
  have ht : 2*dist x 1/d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  rw [bump,min_eq_left (by linarith),max_eq_right zero_le_one]

lemma supported (hd : 0 < d) (hx : bump d x ≠ 0) : dist x 1 < d := by
  have ha := (bump_nn _ _).lt_of_ne hx.symm
  have hb := (lt_min_iff.mp (lt_of_le_of_lt le_rfl
    ((lt_max_iff.mp ha).resolve_left (lt_irrefl _)))).2
  exact lt_of_mul_lt_mul_left (show 2*dist x 1 < 2*d from (div_lt_iff₀ hd).mp (by linarith))
    (by norm_num : (0:ℝ) ≤ 2)

lemma cap_eq (E : Type) [Fintype E] (hd : 0 < d) :
    Laplace.cap (1:Links E) d = ball 1 d := by
  ext g
  rw [Laplace.cap_one hd,mem_ball,dist_pi_lt_iff hd]
  exact forall_congr' fun e => by
    change ‖(g e).val - (1:Tree.Mat)‖ < d ↔ dist (g e).val (1:Tree.Mat) < d
    rw [dist_eq_norm]

end ChargeLimit.Bulk
