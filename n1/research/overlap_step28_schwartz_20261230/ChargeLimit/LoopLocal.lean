import ChargeLimit.LoopCut

/-! A fixed third derivative bound for the cutoff term on a neighborhood of the origin. -/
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

open TraceBound (rows cols)

variable {P : ℝ}

open Chart.Coordinates (classical data)
open Fluctuation (gaugeLoop gaugeForm)

def LocalBound (c : SU2 → ℝ) (r M : ℝ) := ∀ b : Box, ‖b‖ ≤ r →
  ContDiffAt ℝ ∞ (localCut c) b ∧ thirdNorm (localCut c) b ≤ M

lemma local_bound (hc : IsCutoff c) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ LocalBound c r M := by
  let m := thirdNorm (localCut c) 0
  have h : ∀ᶠ b in 𝓝 (0:Box), thirdNorm (localCut c) b < m+1 :=
    (jerk_cont (cut_near hc).self_of_nhds).eventually (gt_mem_nhds (lt_add_one m))
  obtain ⟨b,hb,he⟩ := Metric.mem_nhds_iff.mp ((cut_near hc).and h)
  refine ⟨b/2,m+1,half_pos hb,add_pos_of_nonneg_of_pos (third_nonneg _ _) one_pos,fun u hu => ?_⟩
  have hv := he (show u ∈ ball (0:Box) b by
    rw [mem_ball,dist_zero_right]; exact hu.trans_lt (half_lt_self hb))
  exact ⟨hv.1,hv.2.le⟩

lemma local_error (hc : IsCutoff c) (h : LocalBound c r M) {u : Box} (hu : ‖u‖ ≤ r) :
    |localCut c u - localCut c 0 - diag (localCut c) 0 u / 2| ≤ M * ‖u‖ * ‖u‖^2 := by
  have he (s) (hs : s ∈ Icc (0:ℝ) 1) : ‖line 0 u s‖ ≤ r := by
    rw [line,zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hu
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 2 (localCut c) (line 0 u s) :=
    (h _ (he s hs)).1.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))
  have hb := taylor (f:=fun s => localCut c (line 0 u s))
    (g:=fun s => fderiv ℝ (localCut c) (line 0 u s) u)
    (k:=fun s => diag (localCut c) (line 0 u s) u) (l:=jerk (localCut c) u)
    (fun s hs => ⟨Chart.first (hd s hs),Chart.second (hd s hs) u,
      has_jerk u (h _ (he s hs)).1,jerk_bound _ (h _ (he s hs)).2⟩)
  simpa only [Chart.start,cut_flat hc,sub_zero,line,zero_add,one_smul,zero_smul] using hb

end ChargeLimit.FreeHessian
