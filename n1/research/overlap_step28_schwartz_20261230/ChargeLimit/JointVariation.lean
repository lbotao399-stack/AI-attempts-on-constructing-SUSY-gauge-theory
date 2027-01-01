import ChargeLimit.JointScale

/-! Schur coefficient for simultaneous period, velocity and inverse-temperature variation in the large-signal regime. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart.Coordinates (total_smul)

theorem varying (hc : IsCutoff c)
    {ι : Type*} {l : Filter ι} {B u : ι → ℝ} {n : ι → ℕ+}
    {A : (i : ι) → Tree.Links (n i)}
    (hb : Tendsto B l atTop) (hu : Tendsto u l (𝓝 0)) (hn : ∀ᶠ i in l, u i ≠ 0)
    (ha : ∀ᶠ i in l, Forest.mass (A i) ≤ R)
    (ht : Tendsto (fun i => (m (n i):ℝ) / (B i * u i^2)) l (𝓝 0)) :
    Tendsto (fun i => Laplace.rate (B i) c (Tree.lift (A i) (u i)) / (u i)^2 -
      Tree.effective (A i) / 4) l (𝓝 0) := by
  obtain ⟨δ,C,K,hd,hc',_,h⟩ := schur_estimate hc
  have he := (ht.const_mul K).add (((hu.abs.mul_const (R+1)).const_mul C).mul_const R)
  simp only [mul_zero,abs_zero,zero_mul,add_zero] at he
  have hh := (hu.pow 2).mul_const R
  rw [zero_pow (by decide),zero_mul] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hb.eventually h,hn,ha,hh.eventually (gt_mem_nhds hd)] with i hi hn' ha' hr
  have hm : Forest.mass (u i • A i) < δ := by
    rw [total_smul]
    exact (mul_le_mul_of_nonneg_left ha' (sq_nonneg _)).trans_lt hr
  rw [Real.norm_eq_abs]
  exact ray_error hn' hc' ha' (hi _ hm).2

end ChargeLimit.Gibbs
