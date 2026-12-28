import LocalBounds.TimeMargin
import LocalBounds.TimeLocal

/-!
# Values at fixed sites from shrinking time tests

For each fixed cutoff the translation orbit is norm continuous.
The dyadic smear converges in operator norm to the actual translate.
No uniform continuity in the cutoff is used.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest)
local notation "OpH" => H →L[ℂ] H

def Compose.lineOperator (x : Spacetime) : Ops D :=
  (Chart.line x).operator g pos (A:=A) (B:=oppositePoint A) (fun _ _ => rfl) f

theorem Compose.line_cut (he : 0 < e) (x : Spacetime) :
    s.compress he.le (lineOperator g pos A f x) =
      ∫ t : ℝ, f t • (m.tr e).orbit (A.block e) (x+t • basis 0) :=
  Chart.compressed (Chart.line x) g pos (A:=A) (B:=oppositePoint A) (fun _ _ => rfl) f he

theorem Compose.site_concentrate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {U : ℝ → Y} (hc : Continuous U)
    (hi : ∀ j, Integrable (fun t => siteTest j t • U t)) :
    Tendsto (fun j => ∫ t, siteTest j t • U t) atTop (𝓝 (U 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) (ε/2) (by positivity)
  have shrink : Tendsto (fun j : ℕ => innerTime.rOut / 2^j) atTop (𝓝 (0:ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=innerTime.rOut)).mul
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop)
  filter_upwards [shrink.eventually (gt_mem_nhds hδ)] with j hj
  rw [dist_eq_norm]
  have eq : (∫ t, siteTest j t • U t) - U 0 = ∫ t, siteTest j t • (U t - U 0) := by
    simp_rw [smul_sub]
    rw [integral_sub (hi j) ((siteTest j).integrable.smul_const _),integral_smul_const,
      show (∫ t, siteTest j t) = 1 from timeBump_mass innerTime j,one_smul]
  rw [eq]
  have b : Integrable (fun t => ‖siteTest j t‖ * (ε/2)) := (siteTest j).integrable.norm.mul_const _
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le b ?_) ?_
  · filter_upwards with u
    by_cases hu : siteTest j u = 0
    · simp [hu]
    have hs := timeBump_support innerTime j (show u ∈ Function.support ⇑(siteTest j) from hu)
    rw [Metric.mem_closedBall] at hs
    have hm := h (hs.trans_lt hj)
    rw [dist_eq_norm] at hm
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)
  · rw [integral_mul_const,site_mass,one_mul]; linarith

def Compose.siteRead (j : ℕ) (x : Spacetime) := lineOperator g pos A (siteTest j) x

theorem Compose.site_cut_limit (he : 0 < e) (x : Spacetime) :
    Tendsto (fun j => cutAt s e (siteRead g pos A j x)) atTop
      (𝓝 ((m.tr e).orbit (A.block e) x)) := by
  let U : ℝ → OpH := fun t => (m.tr e).orbit (A.block e) ((Chart.line x).eval t)
  have hc : Continuous U := ((m.tr e).differentiable _).continuous.comp (Chart.line x).cont
  have hi (j : ℕ) : Integrable (fun t => siteTest j t • U t) :=
    smear_integrable volume (siteTest j) hc fun _ => (m.tr e).bound _ _
  have h := site_concentrate hc hi
  rw [show U 0 = (m.tr e).orbit (A.block e) x from by simp [U,Chart.line]] at h
  apply h.congr
  intro j
  rw [cutAt,dif_pos he]
  exact (line_cut g pos A _ he x).symm

theorem Compose.site_cut_value (he : 0 < e) (x : Spacetime) :
    limUnder atTop (fun j => cutAt s e (siteRead g pos A j x)) =
      (m.tr e).orbit (A.block e) x := (site_cut_limit g pos A he x).limUnder_eq

#print axioms XuGap.Compose.line_cut
#print axioms XuGap.Compose.site_concentrate
#print axioms XuGap.Compose.site_cut_limit
#print axioms XuGap.Compose.site_cut_value
end XuGap
