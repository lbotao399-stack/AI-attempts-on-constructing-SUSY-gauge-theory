import ChargeLimit.LoopSum

/-! A uniform scalar Taylor estimate on a translated plaquette, with two independent boxes of link angles. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

open Asymptotic (Phase size form)

lemma partial_smooth {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : Box → Box → D} (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun b => fderiv ℝ (f b)) := by
  have hr : ContDiff ℝ ∞
      (Function.uncurry (fun x : Box × Box => f x.1)) :=
    h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hr.fderiv contDiff_snd (by simp)

def TileBound (M : ℝ) := ∀ b z : Box, ‖b‖ ≤ 1 → ‖z‖ ≤ 1 → thirdNorm (tile b) z ≤ M

lemma tile_bound : ∃ M : ℝ, 0 < M ∧ TileBound M := by
  have h : ContDiff ℝ ∞ (Function.uncurry tile) := local_smooth
  have hd := (partial_smooth (partial_smooth (partial_smooth h))).continuous
  obtain ⟨m,hm⟩ := (isCompact_closedBall (0:Box × Box) 1).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max 1 m,lt_max_of_lt_left one_pos,fun b z hb hz => ?_⟩
  exact (hm (b,z) (by rw [mem_closedBall,dist_zero_right,Prod.norm_def]; exact max_le hb hz)).trans
    (le_max_right _ _)

lemma tile_error (h : TileBound M) {b z : Box} (hb : ‖b‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    |tile b z - tile b 0 - fderiv ℝ (tile b) 0 z - diag (tile b) 0 z / 2| ≤
      M * ‖z‖ * ‖z‖^2 := by
  have he (s) (hs : s ∈ Icc (0:ℝ) 1) : ‖line 0 z s‖ ≤ 1 := by
    rw [line,zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hz
  have hd : ContDiff ℝ ∞ (tile b) := local_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hh := taylor (f:=fun s => tile b (line 0 z s))
    (g:=fun s => fderiv ℝ (tile b) (line 0 z s) z)
    (k:=fun s => diag (tile b) (line 0 z s) z) (l:=jerk (tile b) z)
    (fun s hs => ⟨Chart.first (tile_smooth b).contDiffAt,
      Chart.second (tile_smooth b).contDiffAt z,
      has_jerk z hd.contDiffAt,jerk_bound _ (h _ _ hb (he s hs))⟩)
  simpa only [Chart.start,line,zero_add,one_smul,zero_smul] using hh

end ChargeLimit.FreeHessian
