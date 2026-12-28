import XuGap.TimeExtension
import XuGap.ShortSpan
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# One-sided density with a full infinite column of spectral intervals

Each upper-index block is put in a Banach space before summation.
The summable envelope is for a fixed preliminary smoothing. No
constant from that envelope enters the norm of the final approximant.
-/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

structure PositiveColumn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  B : ℕ → E →L[ℂ] E
  bound : ∀ j, ‖B j‖ ≤ 1
  v : ℕ → E
  rapid : Summable (fun j : ℕ => (1+(j:ℝ)) * ‖v j‖)

variable (A : PositiveColumn E)

def PositiveColumn.term (j : ℕ) := raisedBlock j (A.B j) (A.v j)

def PositiveColumn.wave (z : ℂ) := ∑' j, A.term j z

theorem PositiveColumn.summable {z : ℂ} (hz : z ∈ upperEdge) :
    Summable (fun j => A.term j z) := by
  refine Summable.of_norm_bounded _ (A.rapid.mul_left (Real.exp ‖z‖)) (fun j => ?_)
  exact (raisedBlock_bound j (A.bound j) _ hz).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (Nat.cast_nonneg j))) (Real.exp_pos _).le)

theorem PositiveColumn.slope_limit (z : ℂ) (j : ℕ) :
    Tendsto (fun w => slope (A.term j) z w) (𝓝[upperEdge \ {z}] z)
      (𝓝 (blockGenerator j (A.B j) (A.term j z))) :=
  hasDerivWithinAt_iff_tendsto_slope.mp (raisedBlock_diff _ _ _ _).hasDerivWithinAt

theorem PositiveColumn.slope_bound {z w : ℂ} (hz : z ∈ upperEdge)
    (hw : w ∈ upperEdge \ {z}) (h : ‖w‖ < ‖z‖+1) (j : ℕ) :
    ‖slope (A.term j) z w‖ ≤ Real.exp (‖z‖+1) * ((1+(j:ℝ)) * ‖A.v j‖) := by
  let U := upperEdge ∩ Metric.ball (0:ℂ) (‖z‖+1)
  let K := Real.exp (‖z‖+1) * ((1+(j:ℝ)) * ‖A.v j‖)
  have hc : Convex ℝ U := (convex_halfSpace_im_ge 0).inter (convex_ball _ _)
  have hu : z ∈ U := ⟨hz,by simp⟩
  have hv : w ∈ U := ⟨hw.1, by simpa [Metric.mem_ball] using h⟩
  have ha (x : ℂ) (hx : x ∈ U) : ‖blockGenerator j (A.B j) (A.term j x)‖ ≤ K := by
    have he : ‖x‖ ≤ ‖z‖+1 := by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hx.2).le
    have hb := (raisedBlock_bound j (A.bound j) (A.v j) hx.1).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (norm_nonneg _))
    refine (blockGenerator_bound j (A.bound j) (A.term j x)).trans ?_
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+(j:ℝ))).trans_eq
      (mul_left_comm _ _ _)
  have hdiff := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := A.term j) (fun x _ => (raisedBlock_diff _ _ _ x).hasDerivWithinAt) ha hu hv
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr
    (sub_ne_zero.mpr (show w ≠ z from hw.2)))]
  exact hdiff.trans_eq (mul_comm _ _)

theorem PositiveColumn.regular : DifferentiableOn ℂ A.wave upperEdge := by
  intro z hz
  have ht : Tendsto (fun w => ∑' j, slope (A.term j) z w) (𝓝[upperEdge \ {z}] z)
      (𝓝 (∑' j, blockGenerator j (A.B j) (A.term j z))) := by
    refine tendsto_tsum_of_dominated_convergence (A.rapid.mul_left (Real.exp (‖z‖+1)))
      (A.slope_limit z) ?_
    have he : ∀ᶠ w in 𝓝 z, ‖w‖ < ‖z‖+1 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with w hw hn
    exact A.slope_bound hz hw hn
  have h : HasDerivWithinAt A.wave
      (∑' j, blockGenerator j (A.B j) (A.term j z)) upperEdge z := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [slope_def_module,PositiveColumn.wave]
    rw [((A.summable hw.1).sub (A.summable hz)).tsum_const_smul,
      (A.summable hw.1).tsum_sub (A.summable hz)]
  exact h.differentiableWithinAt

theorem PositiveColumn.approximate {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (a : ℝ → ℂ) (ha : Integrable (fun t : ℝ => a t • A.wave ↑t)) :
    ∃ c : ShortShift r →₀ ℂ,
      ‖(∫ t : ℝ, a t • A.wave ↑t) - shortSum c (fun t => A.wave t)‖ < δ :=
  finite_short_shifts A.regular hr a ha hd

#print axioms XuGap.PositiveColumn.summable
#print axioms XuGap.PositiveColumn.slope_limit
#print axioms XuGap.PositiveColumn.slope_bound
#print axioms XuGap.PositiveColumn.regular
#print axioms XuGap.PositiveColumn.approximate

end XuGap
