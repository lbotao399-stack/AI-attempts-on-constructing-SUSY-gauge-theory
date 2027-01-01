import ChargeLimit.TiltPartition
import ChargeLimit.ForceGlaeser

/-! Sharp sub-Gaussian Laplace transform estimate for all linear readings in the tilted family. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}
variable {L : Space I →L[ℝ] ℝ} {t a b : ℝ}

lemma Lower.variance (hs : Lower r κ (fun _ => 1) V) (hr : 0 < r)
    (hk : 0 < κ) (hd : Potential r V) (L : Space I →L[ℝ] ℝ) :
    covariance r V L L ≤ varianceScale L / κ := by
  have hf : Smooth r L := fun _ _ => L.contDiff.contDiffAt
  have he := hs.poincare hr hk hd hf
  rw [linear_cost,mean_const hr hd] at he
  exact (le_abs_self _).trans ((le_div_iff₀ hk).mpr ((mul_comm _ _).le.trans he))

theorem Lower.partition_bound (hs : Lower r κ (fun _ => 1) V) (hr : 0 < r)
    (hk : 0 < κ) (hd : Potential r V) (L : Space I →L[ℝ] ℝ) (t : ℝ) :
    Real.log (total r (tilt V L t)) ≤ Real.log (total r V) + mean r V L * t +
      varianceScale L / κ / 2 * t^2 := by
  have he := Force.quadratic (tilted_slope hr hd L) (tilted_variance hr hd L)
    (fun s => (hs.tilted hd L s).variance hr hk (hd.tilted _ _) L) t
  rwa [show tilt V L 0 = V by ext; simp [tilt]] at he

lemma laplace_eq (V : Space I → ℝ) (L : Space I →L[ℝ] ℝ) (r t a : ℝ) :
    mean r V (fun x => Real.exp (t*L x-a)) =
      Real.exp (-a) * total r (tilt V L t) / total r V := by
  unfold mean moment total
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [density,tilt,← Real.exp_add]
    congr 1
    ring

theorem Lower.laplace (hs : Lower r κ (fun _ => 1) V) (hr : 0 < r)
    (hk : 0 < κ) (hd : Potential r V) (L : Space I →L[ℝ] ℝ) (t a : ℝ) :
    mean r V (fun x => Real.exp (t*L x-a)) ≤
      Real.exp (mean r V L * t + varianceScale L / κ / 2 * t^2 - a) := by
  have hp := hd.positive hr
  have hq := (hd.tilted L t).positive hr
  rw [laplace_eq,div_le_iff₀ hp,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) hq.ne',Real.log_mul (by positivity) hp.ne',
    Real.log_exp,Real.log_exp]
  linarith only [hs.partition_bound hr hk hd L t]

end ChargeLimit.Brascamp.Mesh
